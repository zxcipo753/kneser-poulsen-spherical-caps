import FourNormalSections

/-! Identification of the block model used for slicing with ordinary
Euclidean (d + 4)-space, including its canonical Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Metric
namespace LiftFour
open FourNormalSections
variable {d : ℕ} {ι : Type*} [Fintype ι]

abbrev Lift (d : ℕ) :=  EuclideanSpace ℝ (Fin d ⊕ Fin 4)

def splitFour : (Lift d) ≃ᵐ (E d) × E4 :=
  ((EuclideanSpace.measurableEquiv _).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))).trans
    ((EuclideanSpace.measurableEquiv (Fin d)).symm.prodCongr
     (EuclideanSpace.measurableEquiv (Fin 4)).symm)

theorem splitFour_preserves : MeasurePreserving (splitFour (d := d)) volume (volume.prod volume) :=
  (((EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).symm).prod
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).symm)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin 4 => ℝ)).comp
      (EuclideanSpace.volume_preserving_measurableEquiv _))

def flat (x : (E d)) : (Lift d) := splitFour.symm (x,0)

theorem split_dist_sq (v w : (Lift d)) :
    dist v w ^ 2 = dist (splitFour v).1 (splitFour w).1 ^ 2 + dist (splitFour v).2 (splitFour w).2 ^ 2 := by
  simp only [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_sum_type]
  rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  rfl

theorem split_flat (v : (Lift d)) (p : (E d)) :
    dist v (flat p) ^ 2 = dist (splitFour v).1 p ^ 2 + ‖(splitFour v).2‖ ^ 2 := by
  rw [split_dist_sq, flat, MeasurableEquiv.apply_symm_apply, dist_zero_right]

theorem ball_preimage (p : (E d)) (r s : ℝ) (hs : 0 ≤ r^2+s) :
    Metric.closedBall (flat p) (Real.sqrt (r^2+s)) = splitFour ⁻¹' liftBall p r s := by
  ext v
  simp only [Metric.mem_closedBall, Set.mem_preimage, liftBall, Set.mem_setOf_eq]
  rw [← sq_le_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hs, split_flat]

theorem union_real (p : ι → (E d)) (r : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    volume.real (⋃ i, Metric.closedBall (flat (p i)) (Real.sqrt (r i ^ 2+s))) =
      (volume.prod volume).real (⋃ i, liftBall (p i) (r i) s) := by
  simp_rw [ball_preimage _ _ _ (add_nonneg (sq_nonneg _) hs)]
  rw [← Set.preimage_iUnion, MeasureTheory.measureReal_def, splitFour_preserves.measure_preimage_equiv]
  rfl

theorem inter_real (p : ι → (E d)) (r : ι → ℝ) (s : ℝ) (hs : 0 ≤ s) :
    volume.real (⋂ i, Metric.closedBall (flat (p i)) (Real.sqrt (r i ^ 2+s))) =
      (volume.prod volume).real (⋂ i, liftBall (p i) (r i) s) := by
  simp_rw [ball_preimage _ _ _ (add_nonneg (sq_nonneg _) hs)]
  rw [← Set.preimage_iInter, MeasureTheory.measureReal_def, splitFour_preserves.measure_preimage_equiv]
  rfl

#print axioms splitFour_preserves
#print axioms union_real
#print axioms inter_real
end LiftFour
