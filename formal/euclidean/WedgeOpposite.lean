import WallCoordinates
import WedgeSlab

/-! At angle π, the canonical Euclidean wedge is a slab in a three-ball. -/
noncomputable section
open MeasureTheory Set Real
namespace WedgeOpposite
open WallSlicing

theorem opposite_volume (a b s : ℝ) : volume (WedgePolar.wedge a b π s) =
    volume (WedgeSlab.slab a (-b) s) := by
  let f := fun p : ℝ × E 2 => ((p.1,p.2 0),p.2 1)
  have hassoc : MeasurePreserving ((MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm) :=
    volume_preserving_prodAssoc.symm
  have hf : MeasurePreserving f := hassoc.comp
    ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod planarCoordinates_preserving)
  have he : f ⁻¹' WedgePolar.wedge a b π s = WedgeSlab.slab a (-b) s := by
    ext p
    obtain ⟨x,v⟩ := p
    simp only [mem_preimage,f,WedgePolar.wedge,WedgePolar.cuts,WedgeSlab.slab,
      mem_setOf_eq, cos_pi, sin_pi, neg_one_mul,zero_mul,add_zero,mem_Icc,norm_sq_two, add_assoc]
    constructor <;> rintro ⟨⟨ha,hb⟩,hc⟩ <;> exact ⟨⟨ha,by linarith⟩,hc⟩
  rw [← he]
  exact (hf.measure_preimage (wedge_measurable ..).nullMeasurableSet).symm

theorem opposite_convex (a b : ℝ) :
    ConvexOn ℝ univ (fun s : ℝ => volume.real (WedgePolar.wedge a b π s)) := by
  simpa only [measureReal_def,opposite_volume] using WedgeSlab.slab_convex a (-b)

#print axioms opposite_convex
end WedgeOpposite
