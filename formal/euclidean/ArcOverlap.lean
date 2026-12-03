import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
/-! Algebraic steps in the polar-coordinate proof for two affine half-spaces.
The first lemma is stated for the sum and absolute difference of the two
angular half-widths. The second is the strict cutoff after taking cosines.
The surrounding Euclidean volume and integration arguments are in the paper. -/
namespace ArcOverlap

def lineOverlap (m n t : ℝ) : ℝ := max (m-t) 0 - max (n-t) 0

theorem circular_excess (P m n α : ℝ) (hαP : α ≤ P)
    (hnm : n ≤ m) (hnP : n ≤ P) (hnm' : n ≤ 2*P-m) :
    lineOverlap m n α + lineOverlap m n (2*P-α) - 2*lineOverlap m n P =
      max (min m (2*P-m) - max n α) 0 := by
  unfold lineOverlap
  rw [max_eq_right (show n-(2*P-α) ≤ 0 by linarith),
      max_eq_right (show n-P ≤ 0 by linarith)]
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem cosine_cutoff (ρ a b c : ℝ) (hr : 0 < ρ)
    (ha : 0 ≤ ρ^2-a^2) (hb : 0 ≤ ρ^2-b^2) :
    |ρ^2*c-a*b| < Real.sqrt (ρ^2-a^2) * Real.sqrt (ρ^2-b^2) ↔
      a^2+b^2-2*a*b*c < ρ^2*(1-c^2) := by
  let X := ρ^2*c-a*b
  let Y := Real.sqrt (ρ^2-a^2) * Real.sqrt (ρ^2-b^2)
  have hY : 0 ≤ Y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hYY : Y^2 = (ρ^2-a^2)*(ρ^2-b^2) := by
    dsimp [Y]
    rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb]
  have hdiff : Y^2-X^2 = ρ^2 * (ρ^2*(1-c^2) - (a^2+b^2-2*a*b*c)) := by
    rw [hYY]; dsimp [X]; ring
  change |X| < Y ↔ _
  rw [← sq_lt_sq₀ (abs_nonneg X) hY, sq_abs]
  constructor
  · intro h
    have hp : 0 < ρ^2 * (ρ^2*(1-c^2) - (a^2+b^2-2*a*b*c)) :=
      hdiff ▸ sub_pos.mpr h
    exact sub_pos.mp ((mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp hp)
  · intro h
    have hp := mul_pos (sq_pos_of_pos hr) (sub_pos.mpr h)
    rw [← hdiff] at hp
    exact sub_pos.mp hp

#print axioms circular_excess
#print axioms cosine_cutoff
end ArcOverlap
