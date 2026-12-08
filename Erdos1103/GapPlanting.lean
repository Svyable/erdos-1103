module
import Lean

@[expose] public section
namespace Erdos1103

theorem planting_numerators {a t T : Int}
    (hao : a % 2 = 1) (ht : 0 < t) (htT : t < T)
    (h4 : t % 4 = 0) (hT4 : T % 4 = 0) :
    -t ≠ 0 ∧ 2*T-t ≠ 0 ∧ 2*a-t ≠ 0 ∧ 2*T+2*a-t ≠ 0 ∧
    T-t ≠ 0 ∧ -2*a-t ≠ 0 := by omega

theorem legal_intermediate_has_multiple_four {x y : Int}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hpair : (x+y) % 4 ≠ 0) :
    (y-x) % 4 = 0 := by omega

theorem mod_nine_blocks_gap_four {x : Int}
    (hsat : x % 9 = 2 ∨ x % 9 = 7) :
    (x + 4 + 21) % 9 = 0 ∨ (2*x + 4) % 9 = 0 := by omega

end Erdos1103

#print axioms Erdos1103.planting_numerators
#print axioms Erdos1103.legal_intermediate_has_multiple_four
#print axioms Erdos1103.mod_nine_blocks_gap_four
