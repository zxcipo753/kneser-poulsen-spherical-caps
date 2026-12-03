import RidgeMeasure

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CurvedKP

/-- The radial Jacobian of the three-dimensional gnomonic and Klein charts. -/
def chartWeight (κ t : ℝ) : ℝ := 1/(1+κ*t)^2

private theorem chart_mass (κ a z : ℝ) (haz : a ≤ z)
    (dom : ∀ t ∈ Icc a z, 0 < 1+κ*t) :
    (∫ t in a..z, chartWeight κ t) = z/(1+κ*z)-a/(1+κ*a) := by
  have der (x : ℝ) (hx : x ∈ uIcc a z) :
      HasDerivAt (fun t : ℝ => t/(1+κ*t)) (chartWeight κ x) x := by
    have hpos := dom x (by simpa [uIcc_of_le haz] using hx)
    have d := (hasDerivAt_id' x).div (((hasDerivAt_id' x).const_mul κ).const_add 1) hpos.ne'
    convert d using 1; dsimp [chartWeight]; ring
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt der
  apply ContinuousOn.intervalIntegrable
  unfold chartWeight
  apply ContinuousOn.div continuousOn_const (by fun_prop)
  intro x hx
  exact pow_ne_zero 2 (dom x (by simpa [uIcc_of_le haz] using hx)).ne'

/-- The chart-volume measure of a radial annulus with the two original
affine cuts imposed. This integrates the actual clipped Euclidean measure. -/
def chartAnnulus (n : Fin 2 → WallSlicing.E 3) (b : Fin 2 → ℝ) (κ a z : ℝ) : ℝ :=
  ∫ s in Ioc a z, chartWeight κ s ∂clippedRadialMeasure n b

private theorem annulus_bounds (n : Fin 2 → WallSlicing.E 3) (b : Fin 2 → ℝ)
    (κ a z : ℝ) (haz : a ≤ z) (dom : ∀ t ∈ Icc a z, 0 < 1+κ*t) :
    let D := density (flatVolume n b)
    let width := z/(1+κ*z)-a/(1+κ*a)
    D a*width ≤ chartAnnulus n b κ a z ∧ chartAnnulus n b κ a z ≤ D z*width := by
  dsimp only
  let D := density (flatVolume n b)
  obtain ⟨hμ,hn⟩ := ridge_measure_density (by decide) (by decide) n b
  have mon : Monotone D := ridge_density_mono (by decide) (by decide) n b
  have cw : ContinuousOn (chartWeight κ) (uIcc a z) := by
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    exact pow_ne_zero 2 (dom x (by simpa [uIcc_of_le haz] using hx)).ne'
  have pos (x : ℝ) : 0 ≤ chartWeight κ x := by unfold chartWeight; positivity
  have hi : IntervalIntegrable (fun t => D t*chartWeight κ t) volume a z :=
    mon.intervalIntegrable.mul_continuousOn cw
  have id' : chartAnnulus n b κ a z = ∫ t in a..z, D t*chartWeight κ t := by
    rw [chartAnnulus,hμ,setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (mon.measurable.ennreal_ofReal.aemeasurable) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))
      _ measurableSet_Ioc, intervalIntegral.integral_of_le haz]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    exact congrArg (fun y : ℝ => y * chartWeight κ x) (ENNReal.toReal_ofReal (hn x))
  rw [id',← chart_mass κ a z haz dom,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on haz (cw.intervalIntegrable.const_mul (D a)) hi
    exact fun x hx => mul_le_mul_of_nonneg_right (mon hx.1) (pos x)
  · apply intervalIntegral.integral_mono_on haz hi (cw.intervalIntegrable.const_mul (D z))
    exact fun x hx => mul_le_mul_of_nonneg_right (mon hx.2) (pos x)

/-- Equal increments in z=s/(1+κs) give nondecreasing actual chart-volume
increments. For κ=-1 the Klein domain is s<1, for κ=1 every finite s is allowed. -/
theorem curved_two_cut_jacobian_sign (n : Fin 2 → WallSlicing.E 3) (b : Fin 2 → ℝ)
    (κ l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r)
    (dom : ∀ t ∈ Icc l r, 0 < 1+κ*t)
    (eqstep : c/(1+κ*c)-l/(1+κ*l) = r/(1+κ*r)-c/(1+κ*c)) :
    chartAnnulus n b κ l c ≤ chartAnnulus n b κ c r := by
  have left := (annulus_bounds n b κ l c hl fun t ht => dom t ⟨ht.1,ht.2.trans hr⟩).2
  have right := (annulus_bounds n b κ c r hr fun t ht => dom t ⟨hl.trans ht.1,ht.2⟩).1
  exact left.trans (eqstep ▸ right)

#print axioms curved_two_cut_jacobian_sign
end CurvedKP
