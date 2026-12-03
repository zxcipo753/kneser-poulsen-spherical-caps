import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set Metric
namespace CurvedKP

private theorem radial_FTC (F f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (der : ∀ x, HasDerivAt F (f x) x) (hc : Continuous f)
    (outside : ∀ r, R ≤ r → f r = 0) (edge : F R = 0) :
    (∫ r in Ioi (0:ℝ), f r) = -F 0 := by
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (s:=Ioc 0 R) measurableSet_Ioi
    (fun _ hx => hx.1) (by
      intro x hx
      exact outside x (by by_contra! h; exact hx.2 ⟨hx.1,h.le⟩))]
  rw [← intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (hc.intervalIntegrable _ _),edge,zero_sub]

/-- Integration over two positive normal coordinates at an arbitrary quadratic
base value u. Take R outside the support of the translated radial test. -/
theorem normal_two (η η₁ : ℝ → ℝ) (u R : ℝ) (hR : 0 ≤ R)
    (dη : ∀ x, HasDerivAt η (η₁ x) x) (c₁ : Continuous η₁)
    (cut : ∀ x, u+R^2 ≤ x → η x = 0 ∧ η₁ x = 0) :
    (∫ y : EuclideanSpace ℝ (Fin 2), -η₁ (u+‖y‖^2)) = Real.pi*η u := by
  let F := fun r : ℝ => -η (u+r^2)/2
  have dF (r : ℝ) : HasDerivAt F (r * -η₁ (u+r^2)) r := by
    have du : HasDerivAt (fun t : ℝ => u+t^2) (2*r) r := by convert ((hasDerivAt_id r).pow 2).const_add u using 1; simp
    convert (((dη (u+r^2)).comp r du).neg.div_const 2) using 1; dsimp [F,Function.comp_def]; ring
  have h := radial_FTC F _ hR dF (by fun_prop) (by
    intro r hr
    rw [(cut _ (by nlinarith [sq_le_sq' (by linarith : -r ≤ R) hr])).2,mul_neg, mul_zero,neg_zero])
    (by simp [F,(cut _ le_rfl).1])
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => -η₁ (u+r^2))]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, pow_one, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k:=1) (by simp)]
  rw [h]
  simp [F, ENNReal.toReal_ofReal Real.pi_nonneg]
  ring

/-- The exact four-normal identity for either sign of the base quadratic form.
The variable u may in particular be negative. -/
theorem normal_four (η η₁ η₂ : ℝ → ℝ) (u R : ℝ) (hR : 0 ≤ R)
    (dη : ∀ x, HasDerivAt η (η₁ x) x) (d₁ : ∀ x, HasDerivAt η₁ (η₂ x) x)
    (c₂ : Continuous η₂) (cut : ∀ x, u+R^2 ≤ x → η x = 0 ∧ η₁ x = 0 ∧ η₂ x = 0) :
    (∫ y : EuclideanSpace ℝ (Fin 4), η₂ (u+‖y‖^2)) = Real.pi^2*η u := by
  let F := fun r : ℝ => (r^2*η₁ (u+r^2)-η (u+r^2))/2
  have dF (r : ℝ) : HasDerivAt F (r^3 * η₂ (u+r^2)) r := by
    have dp : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by convert (hasDerivAt_id r).pow 2 using 1; simp
    have du := dp.const_add u
    convert (((dp.mul ((d₁ _).comp r du)).sub ((dη _).comp r du)).div_const 2) using 1; dsimp [F,Function.comp_def]; ring
  have h := radial_FTC F _ hR dF (by fun_prop) (by
    intro r hr
    rw [(cut _ (by nlinarith [sq_le_sq' (by linarith : -r ≤ R) hr])).2.2,mul_zero])
    (by simp [F,(cut _ le_rfl).1,(cut _ le_rfl).2.1])
  rw [integral_fun_norm_addHaar volume (fun r : ℝ => η₂ (u+r^2))]
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k:=2) (by simp)]
  have hπ : 0 ≤ Real.pi^2 / 2 := by positivity
  simp [F,h,Nat.factorial,ENNReal.toReal_ofReal hπ]
  ring

#print axioms normal_two
#print axioms normal_four
end CurvedKP
