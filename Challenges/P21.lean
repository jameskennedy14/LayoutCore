import LayoutCore
open LayoutCore

namespace TLB.P21

/-- Tier 1 (prove or disprove). LayoutUtils.h documents that `supremum` errors out when
no common order exists, e.g. for [a, b] and [b, a]; `operator*` relies on it to reject
products whose shared in-dims appear in opposite orders. Claim: the product below,
whose in-dims are [register, lane] and [lane, register], is rejected. -/
def A : LL := ⟨[(REG, [[1]]), (LANE, [[2]])], [(DIM 0, 2)]⟩
def B : LL := ⟨[(LANE, [[1]]), (REG, [[2]])], [(DIM 0, 2)]⟩

abbrev stmt : Prop := mul A B = none

end TLB.P21
