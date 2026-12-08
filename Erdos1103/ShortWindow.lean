module
public import Mathlib.Tactic
public import Mathlib.Data.Nat.Basic

@[expose] public section
namespace Erdos1103.ShortWindow

theorem one_hit_per_modulus {L H d n m : ℕ}
    (hn : L ≤ n ∧ n ≤ L + H) (hm : L ≤ m ∧ m ≤ L + H)
    (hdn : d ∣ n) (hdm : d ∣ m) (hd : H < d) : n = m := by
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hpos : 0 < m - n := by omega
    have hdiv : d ∣ m - n := Nat.dvd_sub hdm hdn
    have hsize := Nat.le_of_dvd hpos hdiv
    omega
  · have hpos : 0 < n - m := by omega
    have hdiv : d ∣ n - m := Nat.dvd_sub hdn hdm
    have hsize := Nat.le_of_dvd hpos hdiv
    omega

theorem positive_after_tail {main rounding middle tail survivors : ℝ}
    (hM : 0 < main) (hR : rounding ≤ main / 8)
    (hMid : middle ≤ main / 8) (hT : tail ≤ main / 8)
    (hS : main - rounding - middle - tail ≤ survivors) :
    main / 2 < survivors := by linarith

end Erdos1103.ShortWindow

#print axioms Erdos1103.ShortWindow.one_hit_per_modulus
#print axioms Erdos1103.ShortWindow.positive_after_tail
