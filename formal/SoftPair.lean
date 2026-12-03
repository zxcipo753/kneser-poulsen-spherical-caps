import PairCoordinates
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory Set WallSlicing Metric
open scoped RealInnerProductSpace
namespace CurvedKP

/-- Full spherical pair sign with a product of smoothed one-sided steps.
Each step is the distribution function of its own probability law and may
have atoms. All integrations and all remaining thresholds are explicit. -/
theorem soft_pair_sign {m k : ℕ} (hm : 3 ≤ m) (hk : k < m) (p q : E (m+2))
    (n : Fin k → E (m+2)) (ν : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    (g h : ℝ → ℝ) (cg : Continuous g) (ch : Continuous h)
    (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x) (f : ℝ → ℝ) (cf : Continuous f)
    (l c r : ℝ) (hl : l ≤ c) (hr : c ≤ r) (hz : ∫ t in l..r, f t = 0)
    (left : ∀ t, t ≤ c → f t ≤ 0) (right : ∀ t, c ≤ t → 0 ≤ f t)
    (supp : ∀ t, t ∉ Ioc l r → f t = 0) :
    0 ≤ ∫ x : E (m+2), (∏ i, (ν i).real (Iic (inner (n i) x))) *
      (g (inner p x)*h (inner q x)*f (‖x‖^2)) := by
  let μ := Measure.pi ν
  let W := fun x : E (m+2) => g (inner p x)*h (inner q x)*f (‖x‖^2)
  have cw : Continuous W := by unfold W; fun_prop
  have iw : Integrable W := by
    apply cw.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E (m+2)) (|r|+1))
    intro x hx
    have norm : |r|+1 < ‖x‖ := by simpa [mem_closedBall,not_le] using hx
    have outside : ‖x‖^2 ∉ Ioc l r := by
      intro h
      nlinarith [le_abs_self r,abs_nonneg r,h.2,sq_nonneg (‖x‖-1)]
    simp [W,supp _ outside]
  let S : Set ((Fin k → ℝ) × E (m+2)) := {z | ∀ i, z.1 i ≤ inner (n i) z.2}
  have ms : MeasurableSet S := by
    unfold S
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) (by fun_prop)
  let F := S.indicator (fun z => W z.2)
  have prod : Integrable (fun z : (Fin k → ℝ) × E (m+2) => W z.2) (μ.prod volume) := by
    simpa only [one_mul] using (integrable_const (μ:=μ) (c:=(1:ℝ))).mul_prod iw
  have hi : Integrable F (μ.prod volume) := prod.indicator ms
  have nonneg : 0 ≤ ∫ z, F z ∂μ.prod volume := by
    rw [integral_prod F hi]
    apply integral_nonneg
    intro a
    have eq (x : E (m+2)) : F (a,x) = g (inner p x)*h (inner q x)*
        ({y | ∀ i, a i ≤ inner (n i) y} : Set (E (m+2))).indicator (fun y => f (‖y‖^2)) x := by
      by_cases hx : ∀ i, a i ≤ inner (n i) x <;> simp [F,S,W,Set.indicator,hx]
    simpa only [eq] using (ambient_pair_sign hm hk p q n a g h hg hh f cf l c r hl hr hz left right supp)
  have avg (x : E (m+2)) :
      (∫ a, F (a,x) ∂μ) = (∏ i, (ν i).real (Iic (inner (n i) x))) * W x := by
    let K : Set (Fin k → ℝ) := Set.pi univ (fun i => Iic (inner (n i) x : ℝ))
    have eq (a : Fin k → ℝ) : F (a,x) = K.indicator (fun _ => W x) a := by
      have iff : a ∈ K ↔ ∀ i, a i ≤ inner (n i) x :=
        ⟨fun h i => h i (mem_univ i), fun h i _ => h i⟩
      simp only [F,S,Set.indicator,mem_setOf_eq,iff]
    simp_rw [eq]
    have mk : MeasurableSet K := MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
    rw [integral_indicator mk,setIntegral_const]
    simp only [K,μ,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,smul_eq_mul]
  rw [integral_prod_symm F hi] at nonneg
  simpa only [avg] using nonneg

#print axioms soft_pair_sign
end CurvedKP
