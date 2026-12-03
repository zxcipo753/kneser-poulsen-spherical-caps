import WallSlicing
import WedgePolar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Orthogonal coordinates for two genuine cuts of an actual Euclidean
three-ball. The angle includes 0 and π, so parallel and antiparallel normals
are covered by the same volume-preserving map. -/
noncomputable section
open MeasureTheory Set Metric Real
open scoped InnerProductSpace ENNReal
namespace WallSlicing

def planarCoordinates (v : E 2) : ℝ × ℝ := (v 0,v 1)

theorem planarCoordinates_preserving : MeasurePreserving planarCoordinates :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

theorem norm_sq_two (v : E 2) : ‖v‖^2 = (v 0)^2 + (v 1)^2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [pow_two]

def cartesian (R : E 3 ≃ₗᵢ[ℝ] E 3) (U : E 2 ≃ₗᵢ[ℝ] E 2) (v : E 3) : (ℝ × ℝ) × ℝ :=
  (((R v) 0, (U (tail (R v))) 0), (U (tail (R v))) 1)

theorem cartesian_preserving (R : E 3 ≃ₗᵢ[ℝ] E 3) (U : E 2 ≃ₗᵢ[ℝ] E 2) :
    MeasurePreserving (cartesian R U) :=
  (volume_preserving_prodAssoc.symm).comp
    (((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
      (planarCoordinates_preserving.comp U.measurePreserving)).comp
        ((split_preserving 2).comp R.measurePreserving))

theorem cartesian_norm (R : E 3 ≃ₗᵢ[ℝ] E 3) (U : E 2 ≃ₗᵢ[ℝ] E 2) (v : E 3) :
    ‖v‖^2 = (cartesian R U v).1.1^2 + (cartesian R U v).1.2^2 + (cartesian R U v).2^2 := by
  calc ‖v‖^2 = ‖R v‖^2 := by rw [R.norm_map]
       _ = ((R v) 0)^2 + ‖tail (R v)‖^2 := norm_sq_head_tail _
       _ = ((R v) 0)^2 + ‖U (tail (R v))‖^2 := by rw [U.norm_map]
       _ = _ := by rw [norm_sq_two]; simp only [cartesian, add_assoc]

/-- Resolve a vector in a plane in polar form, using a positive scale and a
nonnegative vertical coordinate. -/
theorem angle_from_coords {u v l : ℝ} (hv : 0 ≤ v) (hl : 0 < l) (hn : l^2 = u^2+v^2) :
    ∃ α ∈ Icc 0 π, cos α * l = u ∧ sin α * l = v := by
  have hlo : -1 ≤ u/l := (le_div_iff₀ hl).mpr (by nlinarith [sq_nonneg v, sq_nonneg (l+u)])
  have hhi : u/l ≤ 1 := (div_le_iff₀ hl).mpr (by nlinarith [sq_nonneg v, sq_nonneg (l-u)])
  let α := arccos (u/l)
  have hα : α ∈ Icc 0 π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  have hc : cos α * l = u := by rw [cos_arccos hlo hhi, div_mul_cancel₀ _ hl.ne']
  refine ⟨α,hα,hc,?_⟩
  apply (sq_eq_sq₀ (mul_nonneg (sin_nonneg_of_mem_Icc hα) hl.le) hv).mp
  nlinarith [congrArg (fun x : ℝ => x*l^2) (sin_sq_add_cos_sq α),
    congrArg (fun x : ℝ => x^2) hc]

theorem wedge_measurable (a b α s : ℝ) : MeasurableSet (WedgePolar.wedge a b α s) :=
  ((WedgePolar.cuts_measurable ..).preimage measurable_fst).inter
    (isClosed_le (((continuous_fst.fst.pow 2).add (continuous_fst.snd.pow 2)).add
      (continuous_snd.pow 2)) continuous_const).measurableSet

/-- The true volume equals the angle-normalized wedge volume, for every
squared radius with the same angle and normalized offsets. -/
theorem two_cut_wedge (n : Fin 2 → E 3) (b : Fin 2 → ℝ)
    (hn₀ : n 0 ≠ 0) (hn₁ : n 1 ≠ 0) :
    ∃ α ∈ Icc 0 π, ∀ s, volume (region n b s) =
      volume (WedgePolar.wedge (b 0/‖n 0‖) (b 1/‖n 1‖) α s) := by
  obtain ⟨R,hR⟩ := align_first (n 0)
  obtain ⟨U,hU⟩ := align_first (tail (R (n 1)))
  have h0 : 0 < ‖n 0‖ := norm_pos_iff.mpr hn₀
  have h1 : 0 < ‖n 1‖ := norm_pos_iff.mpr hn₁
  have he := norm_sq_head_tail (R (n 1))
  rw [R.norm_map] at he
  obtain ⟨α,hα,hc,hsin⟩ := angle_from_coords (norm_nonneg _) h1 he
  refine ⟨α,hα,fun s => ?_⟩
  have heq : (cartesian R U) ⁻¹' WedgePolar.wedge (b 0/‖n 0‖) (b 1/‖n 1‖) α s = region n b s := by
    ext x
    have ha : (inner (n 0) x : ℝ) = ‖n 0‖ * (R x) 0 := by
      rw [← R.inner_map_map, hR, EuclideanSpace.inner_single_left]
      rfl
    have hb : (inner (n 1) x : ℝ) =
        (R (n 1)) 0 * (R x) 0 + ‖tail (R (n 1))‖ * U (tail (R x)) 0 := by
      rw [← R.inner_map_map, inner_head_tail, ← U.inner_map_map, hU, EuclideanSpace.inner_single_left]
      rfl
    simp only [mem_preimage, WedgePolar.wedge, WedgePolar.cuts, mem_setOf_eq,
      ← cartesian_norm, region, Fin.forall_fin_two, ha, hb, cartesian,
      div_le_iff₀ h0,div_le_iff₀ h1]
    rw [← hc, ← hsin]
    ring_nf
    have hnorm := cartesian_norm R U x
    simp only [cartesian] at hnorm
    rw [hnorm]
    tauto
  rw [← heq]
  exact (cartesian_preserving R U).measure_preimage (wedge_measurable ..).nullMeasurableSet

#print axioms two_cut_wedge
end WallSlicing
