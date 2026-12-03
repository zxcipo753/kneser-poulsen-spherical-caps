import ShellBump
import SphereMeasure

noncomputable section
open Set Metric MeasureTheory Filter
open scoped Topology
namespace CurvedKP

private theorem toPolarIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (H : E → ℝ) (hi : Integrable H μ) :
    Integrable (fun z : sphere (0:E) 1 × Ioi (0:ℝ) => H ((z.2:ℝ) • (z.1:E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E-1))) := by
  let P := homeomorphUnitSphereProd E
  apply (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb P.measurableEmbedding).mp
  have h := (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0:E)).compl).mp hi.integrableOn
  convert h using 1
  funext x
  exact congrArg H (congrArg Subtype.val (P.symm_apply_apply x))

/-- Order of actual surface integrals recovered from small radial bump tests.
A rotation average avoids dividing by an uncomputed radial normalization. -/
theorem surface_order_of_shells {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x₀ : E) (hx₀ : ‖x₀‖=1)
    (F G : E → ℝ) (cF : Continuous F) (cG : Continuous G) (hF : ∀ x, |F x|≤1) (hG : ∀ x, |G x|≤1)
    (comparisons : ∀ w ∈ Ioo (0:ℝ) 1,
      (∫ x, shellBump w (‖x‖^2)*F x ∂μ) ≤ ∫ x, shellBump w (‖x‖^2)*G x ∂μ) :
    (∫ v : sphere (0:E) 1, F v ∂μ.toSphere) ≤ ∫ v : sphere (0:E) 1, G v ∂μ.toSphere := by
  let J := fun x => F x-G x
  have cJ : Continuous J := cF.sub cG
  let D := fun r : ℝ => ∫ v : sphere (0:E) 1, J (r • (v:E)) ∂μ.toSphere
  have cD : Continuous D := by
    apply continuous_of_dominated (bound:=fun _ => (2:ℝ))
    · intro r
      exact (cJ.comp (continuous_const.smul continuous_subtype_val)).aestronglyMeasurable
    · intro r
      apply ae_of_all
      intro v
      change |F _-G _| ≤ 2
      calc _ ≤ |F _|+|G _| := abs_sub _ _
           _ ≤ _ := by linarith [hF (r • (v:E)),hG (r • (v:E))]
    · exact integrable_const _
    · apply ae_of_all; intro v
      exact cJ.comp (continuous_id.smul continuous_const)
  have integr (f : sphere (0:E) 1 → ℝ) (cf : Continuous f) := cf.integrable_of_hasCompactSupport
    (μ:=μ.toSphere) (HasCompactSupport.of_compactSpace f)
  by_contra! bad
  have pos : 0 < D 1 := by
    simp only [D,J,one_smul]
    have iF : Integrable (fun v : sphere (0:E) 1 => F (v:E)) μ.toSphere := integr _ (by fun_prop)
    have iG : Integrable (fun v : sphere (0:E) 1 => G (v:E)) μ.toSphere := integr _ (by fun_prop)
    rw [integral_sub iF iG]
    linarith
  obtain ⟨e,he,near⟩ := Metric.mem_nhds_iff.mp (cD.continuousAt.eventually (Ioi_mem_nhds pos))
  let w := min (e/2) (1/2)
  have hw : 0<w := lt_min (by linarith) (by norm_num)
  have small : w<1 := (min_le_right _ _).trans_lt (by norm_num)
  let η := shellBump w
  have cη : Continuous η := (expNegInvGlue.contDiff (n:=0)).continuous.comp (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))
  have hη (r : ℝ) : 0 ≤ η r := expNegInvGlue.nonneg _
  have top : 0 < η 1 := by apply expNegInvGlue.pos_of_pos; nlinarith [sq_pos_of_pos hw]
  have integ (H : E → ℝ) (cH : Continuous H) : Integrable (fun x => η (‖x‖^2)*H x) μ := by
    apply (show Continuous (fun x : E => η (‖x‖^2)*H x) by fun_prop).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0:E) 2)
    intro x hx
    have hn : 2<‖x‖ := by simpa [mem_closedBall,not_le] using hx
    change shellBump w _ * _ = 0
    rw [shellBump_outside hw.le (Or.inr (by nlinarith [sq_nonneg (‖x‖-1)] : 1+w≤‖x‖^2)),zero_mul]
  have polar (H : E → ℝ) (cH : Continuous H) :
      (∫ x, η (‖x‖^2)*H x ∂μ) = ∫ r : Ioi (0:ℝ), η ((r:ℝ)^2)*
        (∫ v : sphere (0:E) 1, H ((r:ℝ) • (v:E)) ∂μ.toSphere) ∂Measure.volumeIoiPow (Module.finrank ℝ E-1) := by
    apply weighted_spherical_polar
    have h := toPolarIntegrable μ _ (integ H cH)
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos (Subtype.prop _),norm_eq_of_mem_sphere,mul_one] using h
  let H := fun x : E => D ‖x‖
  have cH : Continuous H := cD.comp continuous_norm
  have mean : (∫ x, η (‖x‖^2)*H x ∂μ) = μ.toSphere.real univ * ∫ x, η (‖x‖^2)*J x ∂μ := by
    rw [polar H cH,polar J cJ,← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro r
    have norms (v : sphere (0:E) 1) : ‖(r:ℝ) • (v:E)‖=(r:ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < (r:ℝ) from r.2)]
      simp
    simp only [H,norms,integral_const,smul_eq_mul,D]
    ring
  have order : (∫ x, η (‖x‖^2)*J x ∂μ) ≤ 0 := by
    have eq (x : E) : η (‖x‖^2)*J x = η (‖x‖^2)*F x-η (‖x‖^2)*G x := mul_sub _ _ _
    simp_rw [eq]
    rw [integral_sub (integ F cF) (integ G cG)]
    exact sub_nonpos.mpr (comparisons w ⟨hw,small⟩)
  have positive : 0 < ∫ x, η (‖x‖^2)*H x ∂μ := by
    apply integral_pos_of_integrable_nonneg_nonzero (by fun_prop) (integ H cH)
    · intro x
      by_cases h : |‖x‖^2-1|<w
      · have distle : |‖x‖-1| ≤ |‖x‖^2-1| := by
          rw [show ‖x‖^2-1=(‖x‖-1)*(‖x‖+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤‖x‖+1)]
          nlinarith [mul_nonneg (abs_nonneg (‖x‖-1)) (norm_nonneg x)]
        have hx : ‖x‖ ∈ ball (1:ℝ) e := by rw [mem_ball,Real.dist_eq]; linarith [min_le_left (e/2) (1/2:ℝ)]
        exact mul_nonneg (hη _) (show 0<D ‖x‖ from near hx).le
      · have ho : ‖x‖^2≤1-w ∨ 1+w≤‖x‖^2 := by
          rw [not_lt,le_abs] at h
          rcases h with h|h <;> first | left; linarith | right; linarith
        simp [η,shellBump_outside hw.le ho]
    · exact (show 0<η (‖x₀‖^2)*H x₀ by simpa [H,hx₀] using mul_pos top pos).ne'
  exact (not_lt_of_ge (mean ▸ mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg order)) positive

#print axioms surface_order_of_shells
end CurvedKP
