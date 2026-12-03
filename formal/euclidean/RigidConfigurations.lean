import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic

/-! Equal labelled distance data determine one ambient rigid motion, even for
coincident centres or configurations spanning a lower-dimensional flat. -/
noncomputable section
open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace SevenBallRigid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι]

theorem gram_orthogonal (p q : ι → E)
    (h : ∀ i j, ⟪p i,p j⟫ = ⟪q i,q j⟫) :
    ∃ O : E ≃ₗᵢ[ℝ] E, ∀ i, O (p i) = q i := by
  classical
  let P := Fintype.linearCombination ℝ p
  let Q := Fintype.linearCombination ℝ q
  have norms (x : ι → ℝ) : ‖Q x‖ = ‖P x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
    simp only [P,Q,Fintype.linearCombination_apply,sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,h]
  obtain ⟨g,hg⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  have hg' (x : LinearMap.range P) : P (g x) = x := congrArg Subtype.val (LinearMap.congr_fun hg x)
  let L : LinearMap.range P →ₗᵢ[ℝ] E :=
    { Q.comp g with norm_map' := fun x => (norms (g x)).trans (by rw [hg']; rfl) }
  let O := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.injective_iff_surjective.mp L.extend.injective)
  refine ⟨O,?_⟩
  intro i
  let e : ι → ℝ := Pi.single i 1
  have hp : P e = p i := by simp [P,e,Fintype.linearCombination_apply_single]
  have hq : Q e = q i := by simp [Q,e,Fintype.linearCombination_apply_single]
  let u := P.rangeRestrict e
  have hu : P (g u) = P e := hg' u
  have hu' : Q (g u) = Q e := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [←map_sub, norms, map_sub, hu, sub_self,norm_zero]
  rw [←hp,←hq]
  change L.extend (u : E) = Q e
  rw [LinearIsometry.extend_apply]
  exact hu'

theorem distance_rigid (p q : ι → E) (a : ι) (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ (O : E ≃ₗᵢ[ℝ] E) (b : E), ∀ i, O (p i)+b = q i := by
  let v := fun i => p i - p a
  let w := fun i => q i - q a
  have hn (i : ι) : ‖v i‖ = ‖w i‖ := by simpa [v,w,dist_eq_norm] using h i a
  have hd (i j : ι) : ‖v i-v j‖ = ‖w i-w j‖ := by
    simpa [v,w,dist_eq_norm] using h i j
  have hg (i j : ι) : ⟪v i,v j⟫ = ⟪w i,w j⟫ := by
    have h₁ := norm_sub_sq_real (v i) (v j)
    have h₂ := norm_sub_sq_real (w i) (w j)
    rw [hd,hn,hn] at h₁; linarith
  obtain ⟨O,hO⟩ := gram_orthogonal v w hg
  refine ⟨O,q a-O (p a),?_⟩
  intro i
  have hi := hO i
  simp only [v,w,map_sub] at hi
  calc
    _ = (O (p i) - O (p a)) + q a := by abel
    _ = _ := by rw [hi]; abel

theorem distance_volumes (p q : ι → E) (r : ι → ℝ) (a : ι)
    [MeasurableSpace E] [BorelSpace E]
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    volume (⋃ i, closedBall (p i) (r i)) = volume (⋃ i, closedBall (q i) (r i)) ∧
    volume (⋂ i, closedBall (p i) (r i)) = volume (⋂ i, closedBall (q i) (r i)) := by
  obtain ⟨O,b,hO⟩ := distance_rigid p q a h
  let f := fun x => O x + b
  have hM : MeasurePreserving f (volume : Measure E) volume := by
    exact (measurePreserving_add_right volume b).comp O.measurePreserving
  have preim (i : ι) : f ⁻¹' closedBall (q i) (r i) = closedBall (p i) (r i) := by
    ext x
    simp only [Set.mem_preimage,mem_closedBall,f,← hO i,dist_add_right,O.dist_map]
  constructor
  · have eq : f ⁻¹' (⋃ i, closedBall (q i) (r i)) = ⋃ i, closedBall (p i) (r i) := by
      simp_rw [Set.preimage_iUnion,preim]
    rw [←eq]
    exact hM.measure_preimage (MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet).nullMeasurableSet
  · have eq : f ⁻¹' (⋂ i, closedBall (q i) (r i)) = ⋂ i, closedBall (p i) (r i) := by
      simp_rw [Set.preimage_iInter,preim]
    rw [←eq]
    exact hM.measure_preimage (MeasurableSet.iInter fun _ => isClosed_closedBall.measurableSet).nullMeasurableSet

#print axioms distance_volumes
#print axioms gram_orthogonal
#print axioms distance_rigid
end SevenBallRigid
