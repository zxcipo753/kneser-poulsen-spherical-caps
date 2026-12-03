import RidgeMeasure
import NormalFibres
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace CurvedKP

/-- Descent on the product measure, including arbitrary measurable cap weights
whenever the signed lifted integral is absolutely integrable. -/
theorem weighted_normal_descent {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (Q F : X → ℝ) (η η₁ η₂ : ℝ → ℝ) (B : ℝ)
    (dη : ∀ x, HasDerivAt η (η₁ x) x) (d₁ : ∀ x, HasDerivAt η₁ (η₂ x) x)
    (c₂ : Continuous η₂) (cut : ∀ x, B ≤ x → η x = 0 ∧ η₁ x = 0 ∧ η₂ x = 0)
    (hi : Integrable (fun z : X × EuclideanSpace ℝ (Fin 4) =>
      F z.1 * η₂ (Q z.1+‖z.2‖^2)) (μ.prod volume)) :
    (∫ z : X × EuclideanSpace ℝ (Fin 4), F z.1 * η₂ (Q z.1+‖z.2‖^2) ∂μ.prod volume) =
      Real.pi^2 * ∫ x, F x * η (Q x) ∂μ := by
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let R := Real.sqrt (max 0 (B-Q x))
  have hb : B ≤ Q x+R^2 := by
    dsimp [R]
    rw [Real.sq_sqrt (le_max_left _ _)]
    linarith [le_max_right (0:ℝ) (B-Q x)]
  dsimp only
  rw [integral_const_mul, normal_four η η₁ η₂ (Q x) R (Real.sqrt_nonneg _) dη d₁ c₂
      (fun s hs => cut s (hb.trans hs))]
  ring

/-- A translated compact test applied to the actual squared norm on an affine
ridge, after moving its origin to the foot of the two normal equations. -/
theorem shifted_ridge_sign {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) (f : ℝ → ℝ) (cf : Continuous f)
    (u l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, f t = 0)
    (left : ∀ t, t ≤ c → f t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ f t)
    (supp : ∀ t, t ∉ Ioc l r → f t = 0) :
    0 ≤ ∫ y in {y : WallSlicing.E m | ∀ i, b i ≤ inner (n i) y}, f (u+‖y‖^2) := by
  let g := fun t : ℝ => f (u+t)
  have cg : Continuous g := cf.comp (continuous_const.add continuous_id)
  have zero : ∫ t in (l-u)..(r-u), g t = 0 := by
    simpa [g,intervalIntegral.integral_comp_add_left,add_sub_cancel] using hz
  have pos := ridge_test_positive hm hk n b g cg (l-u) (c-u) (r-u)
    (sub_le_sub_right hl _) (sub_le_sub_right hr _) zero
    (fun t ht => left _ (by linarith)) (fun t ht => right _ (by linarith))
  have outside (t : ℝ) (ht : t ∉ Ioc (l-u) (r-u)) : g t = 0 :=
    supp _ (fun ht' => ht ⟨by linarith [ht'.1],by linarith [ht'.2]⟩)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside,clippedRadialMeasure,
    integral_map (by fun_prop) cg.aestronglyMeasurable] at pos
  exact pos

/-- Fubini in two offset coordinates, allowing additional mixture parameters in X.
The number of surviving affine cuts is k and their thresholds may depend on the slice. -/
theorem sliced_pair_sign {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (n : X → Fin k → WallSlicing.E m) (b : X → Fin k → ℝ)
    (u w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (f : ℝ → ℝ) (cf : Continuous f)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, f t = 0)
    (left : ∀ t, t ≤ c → f t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ f t)
    (supp : ∀ t, t ∉ Ioc l r → f t = 0)
    (hi : Integrable (fun z : X × WallSlicing.E m => w z.1 *
      ({y | ∀ i, b z.1 i ≤ inner (n z.1 i) y} : Set (WallSlicing.E m)).indicator
        (fun y => f (u z.1+‖y‖^2)) z.2) (μ.prod volume)) :
    0 ≤ ∫ z : X × WallSlicing.E m, w z.1 *
      ({y | ∀ i, b z.1 i ≤ inner (n z.1 i) y} : Set (WallSlicing.E m)).indicator
        (fun y => f (u z.1+‖y‖^2)) z.2 ∂μ.prod volume := by
  rw [integral_prod _ hi]
  apply integral_nonneg
  intro x
  have hs : MeasurableSet {y : WallSlicing.E m | ∀ i, b x i ≤ inner (n x i) y} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le measurable_const (by fun_prop)
  dsimp only [Pi.zero_apply]
  rw [integral_const_mul, integral_indicator hs]
  exact mul_nonneg (hw x) (shifted_ridge_sign hm hk (n x) (b x) f cf (u x) l c r
    hl hr hz left right supp)

#print axioms weighted_normal_descent
#print axioms shifted_ridge_sign
#print axioms sliced_pair_sign
end CurvedKP
