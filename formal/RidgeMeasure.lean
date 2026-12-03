import CurvedCore
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Set Metric
open scoped RealInnerProductSpace ENNReal
namespace CurvedKP

def clippedRadialMeasure {m k : ℕ} (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) :
    Measure ℝ := Measure.map (fun x : WallSlicing.E m => ‖x‖^2)
      (volume.restrict {x | ∀ i, b i ≤ inner (n i) x})

private theorem radial_cdf {m k : ℕ} (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) (s : ℝ) :
    (clippedRadialMeasure n b) (Iic s) =
      volume {x : WallSlicing.E m | dist x 0^2 ≤ s ∧ ∀ i, b i ≤ inner (n i) x} := by
  rw [clippedRadialMeasure,Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply ((by fun_prop : Measurable (fun x : WallSlicing.E m => ‖x‖^2)) measurableSet_Iic)]
  simp [inter_def]

private theorem radial_finite {m k : ℕ} (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) (s : ℝ) :
    (clippedRadialMeasure n b) (Iic s) ≠ ∞ := by
  rw [radial_cdf]
  apply ne_top_of_le_ne_top (show volume (closedBall (0 : WallSlicing.E m) (|s|+1)) < ∞ from measure_closedBall_lt_top).ne
  apply measure_mono
  intro x hx
  have h : dist x 0 ^2 ≤ s := hx.1
  change dist x 0 ≤ |s|+1
  nlinarith [le_abs_self s, abs_nonneg s, sq_nonneg (dist x 0-1)]

/-- The actual pushforward of Lebesgue measure of the affine cuts by squared
radius has increasing density W'₊. The cuts may be unbounded. -/
theorem ridge_measure_density {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) :
    clippedRadialMeasure n b = volume.withDensity
      (fun x => ENNReal.ofReal (density (flatVolume n b) x)) ∧
    ∀ x, 0 ≤ density (flatVolume n b) x := by
  let μ := clippedRadialMeasure n b
  let W := flatVolume n b
  have cdf (x : ℝ) : μ.real (Iic x) = W x := congrArg ENNReal.toReal (radial_cdf n b x)
  have fin (x : ℝ) : μ (Iic x) ≠ ∞ := radial_finite n b x
  have hw : Monotone W := fun i j hij => by
    rw [← cdf,← cdf]
    exact measureReal_mono (Iic_subset_Iic.mpr hij) (fin j)
  have cv : ConvexOn ℝ univ W := WallSlicing.clipped_ball_convex hm hk n b 0
  have hmon := ridge_density_mono hm hk n b
  have hn (x : ℝ) : 0 ≤ density W x := by
    rw [density,cv.rightDeriv_eq_sInf_slope_of_mem_interior (by simp)]
    apply le_csInf
    · exact ⟨_,x+1,⟨mem_univ _,by linarith⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hw hz.2.le)) (sub_nonneg.mpr hz.2.le)
  refine ⟨?_,hn⟩
  change μ = volume.withDensity (fun s => ENNReal.ofReal (density W s))
  have finiteI (a b : ℝ) : μ (Ioc a b) ≠ ∞ :=
    ne_top_of_le_ne_top (fin b) (measure_mono (fun _ hx => hx.2))
  apply Measure.ext_of_Ioc' _ _ (fun a b _ => finiteI a b)
  intro a z haz
  have hi : IntervalIntegrable (density W) volume a z := hmon.intervalIntegrable
  have cw : Continuous W := continuous_iff_continuousAt.mpr fun x =>
    continuousAt_iff_continuous_left'_right'.mpr
      ⟨(cv.hasDerivWithinAt_leftDeriv_of_mem_interior (x:=x) (by simp)).continuousWithinAt,
       (cv.hasDerivWithinAt_rightDeriv_of_mem_interior (x:=x) (by simp)).continuousWithinAt⟩
  have integral := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (a:=a) (b:=z) (f:=W) (f':=density W)
    cw.continuousOn
    (fun x _ => cv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)) hi
  rw [intervalIntegral.integral_of_le haz.le] at integral
  rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi.1
    (ae_of_all _ hn),integral, ← cdf,← cdf,← measureReal_diff (Iic_subset_Iic.mpr haz.le) measurableSet_Iic (fin z),
    Iic_diff_Iic,measureReal_def,ENNReal.ofReal_toReal (finiteI a z)]

/-- Signed smooth radial tests with one sign change and zero Lebesgue
integral have nonnegative integral over the clipped ridge. This includes
minus the derivative of any single-peaked compact shell test. -/
theorem ridge_test_positive {m k : ℕ} (hm : 3 ≤ m) (hk : k < m)
    (n : Fin k → WallSlicing.E m) (b : Fin k → ℝ) (f : ℝ → ℝ) (cf : Continuous f)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, f t = 0)
    (left : ∀ t, t ≤ c → f t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ f t) :
    0 ≤ ∫ t in Ioc l r, f t ∂clippedRadialMeasure n b := by
  let D := density (flatVolume n b)
  obtain ⟨hμ,hn⟩ := ridge_measure_density hm hk n b
  have mon : Monotone D := ridge_density_mono hm hk n b
  rw [hμ,setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (mon.measurable.ennreal_ofReal.aemeasurable) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))
      f measurableSet_Ioc]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]
  have h := intervalIntegral.integral_mono_on (μ:=volume) (hl.trans hr)
    ((cf.intervalIntegrable l r).const_mul (D c)) (mon.intervalIntegrable.mul_continuousOn cf.continuousOn)
    (fun t _ => show D c * f t ≤ D t * f t from (le_total t c).elim
      (fun htc => mul_le_mul_of_nonpos_right (mon htc) (left t htc))
      (fun hct => mul_le_mul_of_nonneg_right (mon hct) (right t hct)))
  rw [intervalIntegral.integral_const_mul,hz,mul_zero, intervalIntegral.integral_of_le (hl.trans hr)] at h
  have eqD (x : ℝ) : (ENNReal.ofReal (D x)).toReal = D x := ENNReal.toReal_ofReal (hn x)
  simpa only [eqD] using h

#print axioms ridge_measure_density
#print axioms ridge_test_positive
end CurvedKP
