import WedgeRadial
import WedgeMixture

/-! The nonnegative integral of cylindrical chords with a squared-radius threshold. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace WedgeLayer

def weight (s r : ℝ) : ℝ≥0∞ := ENNReal.ofReal r * ENNReal.ofReal (2*sqrt (s-r^2))

theorem weight_eq {s r : ℝ} (hr : 0 ≤ r) : weight s r = ENNReal.ofReal (2*r*sqrt (s-r^2)) := by
  rw [weight, ← ENNReal.ofReal_mul hr]; congr 1; ring

theorem weight_zero {s r : ℝ} (hr : s ≤ r^2) : weight s r = 0 := by
  simp [weight, sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr)]

theorem layer (s t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ r in Ioi (0:ℝ), if t < r^2 then weight s r else 0) =
        ENNReal.ofReal ((2/3:ℝ)*WedgeMixture.profile (3/2) s t) := by
  classical
  by_cases hts : t ≤ s
  · have hst := sqrt_le_sqrt hts
    have eq : (∫⁻ r in Ioi (0:ℝ), if t < r^2 then weight s r else 0) =
        ∫⁻ r in Ioc (sqrt t) (sqrt s), ENNReal.ofReal (2*r*sqrt (s-r^2)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr; intro r
      have h₁ := sq_sqrt ht
      have h₂ := sq_sqrt (ht.trans hts)
      by_cases hr : 0 < r
      · rw [indicator_of_mem (mem_Ioi.mpr hr)]
        by_cases h : t < r^2
        · rw [if_pos h]
          have hrt : sqrt t < r := by nlinarith [sqrt_nonneg t]
          by_cases hr' : r ≤ sqrt s
          · rw [indicator_of_mem (show r ∈ Ioc (sqrt t) (sqrt s) from ⟨hrt,hr'⟩)]
            exact weight_eq hr.le
          · rw [indicator_of_not_mem (fun h : r ∈ Ioc (sqrt t) (sqrt s) => hr' h.2)]
            apply weight_zero; nlinarith [sqrt_nonneg s]
        · rw [if_neg h,indicator_of_not_mem]
          intro hi; exact h (by nlinarith [hi.1,sqrt_nonneg t])
      · rw [indicator_of_not_mem (show r ∉ Ioi 0 from hr), indicator_of_not_mem]
        intro hi; exact hr ((sqrt_nonneg _).trans_lt hi.1)
    rw [eq, ← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hst,
      WedgeRadial.integral_chord ht hts, WedgeMixture.profile, max_eq_left (sub_nonneg.mpr hts)]
    · exact (show Continuous (fun r : ℝ => 2*r*sqrt (s-r^2)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg (mul_nonneg (by norm_num) ((sqrt_nonneg _).trans hr.1.le)) (sqrt_nonneg _)
  · have hzero : (∫⁻ r in Ioi (0:ℝ), if t < r^2 then weight s r else 0) = 0 := by
      trans (∫⁻ r in Ioi (0:ℝ), (0:ℝ≥0∞))
      swap; · simp
      apply lintegral_congr
      intro r
      split_ifs with h
      · exact weight_zero (by linarith)
      · rfl
    simp [hzero,WedgeMixture.profile,max_eq_right (show s-t ≤ 0 by linarith),Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]

#print axioms layer
end WedgeLayer
