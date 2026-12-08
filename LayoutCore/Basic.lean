/-
  LayoutCore.Basic — a Mathlib-free model of Triton's `LinearLayout`.

  Transcribed from triton-lang/triton @ c2774dc0bc9121d15a2ed0b38ab885179ccae3ad:
    include/triton/Tools/LinearLayout.h, lib/Tools/LinearLayout.cpp, lib/Tools/LayoutUtils.cpp

  Modelling decisions (see README):
  * Dimension names are small Nat tags (`Dim`) so kernel reduction never compares strings.
  * Out-dim sizes are stored as log2, so "sizes are powers of two" holds by construction.
  * Order matters everywhere, exactly as in C++ (`MapVector`), including in `=`.
  * Every definition is structurally recursive so `decide` can evaluate it in the kernel.
  * C++ preconditions that are `assert`s are NOT modelled as failures; the functions are
    total. Items that depend on a precondition state it as an explicit hypothesis.
-/
namespace LayoutCore

/-- Dimension tag. Conventional tags are below; any Nat is allowed. -/
abbrev Dim := Nat

/-- Standard in-dim tags. -/
abbrev REG : Dim := 0
abbrev LANE : Dim := 1
abbrev WARP : Dim := 2
abbrev BLOCK : Dim := 3
abbrev OFFSET : Dim := 4
/-- Standard out-dim tags: `DIM 0` is Triton's "dim0", and so on. -/
abbrev DIM (k : Nat) : Dim := 10 + k

/-- Triton's `LinearLayout`.
  `ins`: ordered in-dims; for in-dim `d`, `bases[i]` is `L(d = 2^i)`, one entry per out-dim.
  `outs`: ordered out-dims with their log2 sizes. In-dim sizes are implicit: 2^(#bases). -/
structure LL where
  ins  : List (Dim × List (List Nat))
  outs : List (Dim × Nat)
deriving DecidableEq, Repr

/-! ## Basic accessors -/

def lookupD (x : List (Dim × Nat)) (d : Dim) : Nat :=
  match x.find? (·.1 == d) with
  | some p => p.2
  | none => 0

def LL.inNames (L : LL) : List Dim := L.ins.map (·.1)
def LL.outNames (L : LL) : List Dim := L.outs.map (·.1)

def LL.hasIn (L : LL) (d : Dim) : Bool := L.inNames.contains d
def LL.hasOut (L : LL) (d : Dim) : Bool := L.outNames.contains d

/-- Bases of in-dim `d` (empty if absent). -/
def LL.basesOf (L : LL) (d : Dim) : List (List Nat) :=
  match L.ins.find? (·.1 == d) with
  | some p => p.2
  | none => []

/-- log2 of the in-dim size. -/
def LL.inLog2 (L : LL) (d : Dim) : Nat := (L.basesOf d).length

/-- log2 of the out-dim size (0 if absent). -/
def LL.outLog2 (L : LL) (d : Dim) : Nat := lookupD L.outs d

/-- `getBasis(inDim, i, outDim)`. -/
def LL.getBasis (L : LL) (d : Dim) (i : Nat) (o : Dim) : Nat :=
  match L.outNames.idxOf? o with
  | some k => ((L.basesOf d).getD i []).getD k 0
  | none => 0

/-! ## apply -/

def xorVec (a b : List Nat) : List Nat := List.zipWith (· ^^^ ·) a b

/-- XOR into `acc` the bases selected by the bits of `x`. Bits of `x` at or above
    `bs.length` are ignored, exactly as in C++ `apply`. -/
def applyDim : List (List Nat) → Nat → List Nat → List Nat
  | [], _, acc => acc
  | b :: bs, x, acc => applyDim bs (x / 2) (if x % 2 = 1 then xorVec acc b else acc)

/-- `LinearLayout::apply`: input is an assoc list in-dim ↦ value (missing dims read as 0);
    output has one entry per out-dim, in order. -/
def apply (L : LL) (x : List (Dim × Nat)) : List Nat :=
  L.ins.foldl (fun acc p => applyDim p.2 (lookupD x p.1) acc) (L.outs.map fun _ => 0)

/-! ## compose (LinearLayout.cpp:903) -/

/-- `L.compose(O)`: each basis of `L` is pushed through `O`; out-dims come from `O`. -/
def compose (L O : LL) : LL :=
  ⟨L.ins.map (fun p => (p.1, p.2.map fun b => apply O (L.outNames.zip b))), O.outs⟩

/-! ## Constructors -/

/-- `identity1D(2^k, inDim, outDim)`. Takes log2 size to keep kernel evaluation cheap. -/
def identity1D (k : Nat) (inD outD : Dim) : LL :=
  ⟨[(inD, (List.range k).map fun i => [2 ^ i])], [(outD, k)]⟩

/-- `zeros1D(2^k, inDim, outDim)`: every basis is 0, out-dim has size 1. -/
def zeros1D (k : Nat) (inD outD : Dim) : LL :=
  ⟨[(inD, List.replicate k [0])], [(outD, 0)]⟩

/-! ## operator* (LinearLayout.cpp:704) and supremum (LayoutUtils.cpp:553) -/

/-- Index of `d` in `xs`, or a large sentinel. -/
def posOf (xs : List Dim) (d : Dim) : Nat := (xs.idxOf? d).getD 1000000

/-- Skip entries of `xs` from index `i` that are already in `res` (the inner `while`s). -/
def skipIn (xs res : List Dim) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i =>
    match xs[i]? with
    | some d => if res.contains d then skipIn xs res f (i + 1) else i
    | none => i

/-- The main loop of `supremum`, with fuel. `none` = "Supremum does not exist". -/
def supLoop (x y : List Dim) : Nat → List Dim → Nat → Nat → Option (List Dim)
  | 0, res, _, _ => some res
  | f + 1, res, i0, j0 =>
    let i := skipIn x res x.length i0
    let j := skipIn y res y.length j0
    match x[i]?, y[j]? with
    | none, none => some res
    | some a, some b =>
      if a = b then
        (if posOf y a < j then none else supLoop x y f (res ++ [a]) (i + 1) (j + 1))
      else
        let candX := if y.contains a ∧ posOf y a ≥ j then posOf y a else 1000000
        let candY := if x.contains b ∧ posOf x b ≥ i then posOf x b else 1000000
        if candX = 1000000 then supLoop x y f (res ++ [a]) (i + 1) j
        else if candY = 1000000 then supLoop x y f (res ++ [b]) i (j + 1)
        else if candX ≤ candY then
          (if posOf y a < j then none else supLoop x y f (res ++ [a]) (i + 1) j)
        else
          (if posOf x b < i then none else supLoop x y f (res ++ [b]) i (j + 1))
    | some a, none => supLoop x y f (res ++ [a]) (i + 1) j
    | none, some b => supLoop x y f (res ++ [b]) i (j + 1)

/-- `supremum(x, y)`: the least ordered list containing both, preferring `x` on ties. -/
def supremum (x y : List Dim) : Option (List Dim) :=
  supLoop x y (x.length + y.length + 1) [] 0 0

/-- Basis `i` of in-dim `d` in `inner * outer`, entry for out-dim `o`. -/
def mulEntry (inner outer : LL) (d : Dim) (i : Nat) (o : Dim) : Nat :=
  let off := if inner.hasIn d then inner.inLog2 d else 0
  if inner.hasIn d ∧ i < inner.inLog2 d then
    (if inner.hasOut o then inner.getBasis d i o else 0)
  else if outer.hasIn d ∧ outer.hasOut o ∧ off ≤ i then
    outer.getBasis d (i - off) o <<< (if inner.hasOut o then inner.outLog2 o else 0)
  else 0

/-- `inner * outer`: direct sum, `inner` minor. `none` iff the dim orders are incompatible
    (C++ hits `llvm_unreachable`). -/
def mul (inner outer : LL) : Option LL := do
  let inDims ← supremum inner.inNames outer.inNames
  let outDims ← supremum inner.outNames outer.outNames
  let outs := outDims.map fun o => (o, inner.outLog2 o + outer.outLog2 o)
  let ins := inDims.map fun d =>
    (d, (List.range (inner.inLog2 d + outer.inLog2 d)).map fun i =>
          outDims.map fun o => mulEntry inner outer d i o)
  pure ⟨ins, outs⟩

/-! ## Well-formedness (`checkInvariants`, minus surjectivity) -/

/-- No duplicate dims, every basis has one entry per out-dim, every entry fits its out-dim.
    (Non-negativity is automatic for `Nat`.) -/
def nodupB : List Dim → Bool
  | [] => true
  | a :: as => !as.contains a && nodupB as

def LL.wf (L : LL) : Bool :=
  nodupB L.inNames && nodupB L.outNames &&
  L.ins.all fun p => p.2.all fun b =>
    b.length == L.outs.length && (b.zip L.outs).all fun (v, o) => v < 2 ^ o.2

/-! ## Surjectivity / injectivity, as mathematical specs (by enumeration) -/

/-- All assignments of in-dim values, in-dim order. Exponential; for small layouts only. -/
def boxes : List (Dim × Nat) → List (List (Dim × Nat))
  | [] => [[]]
  | (d, k) :: r => (List.range (2 ^ k)).flatMap fun v => (boxes r).map ((d, v) :: ·)

def LL.inputs (L : LL) : List (List (Dim × Nat)) := boxes (L.ins.map fun p => (p.1, p.2.length))
def LL.outputs (L : LL) : List (List Nat) := (boxes L.outs).map (·.map (·.2))

/-- Every point of the output space is hit. -/
def Surj (L : LL) : Prop := ∀ y ∈ L.outputs, ∃ x ∈ L.inputs, apply L x = y

/-- Distinct inputs give distinct outputs. -/
def Inj (L : LL) : Prop := ∀ x ∈ L.inputs, ∀ x' ∈ L.inputs, apply L x = apply L x' → x = x'

instance (L : LL) : Decidable (Surj L) := by unfold Surj; infer_instance
instance (L : LL) : Decidable (Inj L) := by unfold Inj; infer_instance

end LayoutCore
