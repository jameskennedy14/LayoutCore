import Challenges.P20
open LayoutCore

namespace TLB.Sol.P20

def L : LL := ⟨[(0, [[1]])], [(1, 2)]⟩
def O : LL := ⟨[(1, [[1], [0]])], [(2, 1)]⟩

theorem neg : ¬ TLB.P20.stmt := fun h =>
  absurd (h L O (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

end TLB.Sol.P20
