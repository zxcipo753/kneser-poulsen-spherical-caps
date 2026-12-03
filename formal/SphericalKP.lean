import EndpointDescent
import SurfaceOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
open Set Metric MeasureTheory Filter
open scoped RealInnerProductSpace Topology
namespace CurvedKP.Endpoint

abbrev UnitSphere (b : ℕ) := sphere (0:E b) 1

def closedIntersection {b n : ℕ} (P : Config b (Fin n)) (a : Fin n → ℝ) : Set (UnitSphere b) :=
  {x | ∀ i, a i ≤ inner (P i:E b) (x:E b)}

private def openIntersection {b n : ℕ} (P : Config b (Fin n)) (a : Fin n → ℝ) : Set (UnitSphere b) :=
  {x | ∀ i, a i < inner (P i:E b) (x:E b)}

private theorem open_measurable {b n : ℕ} (P : Config b (Fin n)) (a : Fin n → ℝ) :
    MeasurableSet (openIntersection P a) := by
  simp only [openIntersection,setOf_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_lt measurable_const (by fun_prop)

private theorem soft_surface {b n : ℕ} [NeZero n] [NeZero b] (hb : 2≤b) (count : n≤b+3)
    (P Q : Config b (Fin n)) (ord : ∀ i j, gram Q i j ≤ gram P i j)
    (a : Fin n → ℝ) {w : ℝ} (hw : 0<w) :
    (∫ x : UnitSphere b, ∏ i, capStep (a i) w (inner (Q i:E b) (x:E b)) ∂volume.toSphere) ≤
     ∫ x : UnitSphere b, ∏ i, capStep (a i) w (inner (P i:E b) (x:E b)) ∂volume.toSphere := by
  choose ν prob cdf hk dh dk using fun i => capStep_law (a i) hw
  letI : ∀ i, IsProbabilityMeasure (ν i) := prob
  let F := fun (X : Config b (Fin n)) (x : E b) => ∏ i, capStep (a i) w (inner (X i:E b) x)
  have ch (i : Fin n) : Continuous (capStep (a i) w) :=
    continuous_iff_continuousAt.mpr (fun t => (dh i t).continuousAt)
  have cont (X : Config b (Fin n)) : Continuous (F X) := by unfold F; fun_prop (disch := assumption)
  have bound (X : Config b (Fin n)) (x : E b) : |F X x| ≤ 1 := by
    dsimp only [F]
    rw [abs_of_nonneg (Finset.prod_nonneg (fun i _ => (capStep_range (a i) w _).1))]
    exact Finset.prod_le_one (fun i _ => (capStep_range (a i) w _).1) (fun i _ => (capStep_range (a i) w _).2)
  apply surface_order_of_shells volume (P 0:E b) (by simp) (F Q) (F P) (cont Q) (cont P) (bound Q) (bound P)
  intro u hu
  obtain ⟨dη,dg,cg₁,cut,hz,left,right,supp,_,_⟩ := shellBump_test hu.1 hu.2
  exact spherical_radial_comparison hb count P Q ord ν _ _ _ cdf dh dk hk _ _ _ dη dg cg₁
    2 (by norm_num) cut (1-u) 1 (1+u) (by linarith [hu.1]) (by linarith [hu.1]) hz left right supp

/-- Endpoint comparison for the actual surface measure of intersections of
closed spherical caps. All cap thresholds are real and include limiting caps. -/
theorem spherical_intersection {b n : ℕ} [NeZero n] (hb : 2≤b) (count : n≤b+3)
    (P Q : Config b (Fin n)) (ord : ∀ i j, gram Q i j ≤ gram P i j) (a : Fin n → ℝ) :
    volume.toSphere.real (closedIntersection Q a) ≤ volume.toSphere.real (closedIntersection P a) := by
  letI : NeZero b := ⟨by omega⟩
  let w := fun t : ℕ => 1/((t:ℝ)+1)
  have hw (t : ℕ) : 0<w t := by unfold w; positivity
  have lim : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let val := fun (X : Config b (Fin n)) t => ∫ x : UnitSphere b,
    ∏ i, capStep (a i) (w t) (inner (X i:E b) (x:E b)) ∂volume.toSphere
  have conv (X : Config b (Fin n)) : Tendsto (val X) atTop (𝓝 (volume.toSphere.real (closedIntersection X a))) := by
    have mstep (t : ℕ) (i : Fin n) : Measurable (capStep (a i) (w t)) := by
      unfold capStep
      exact Real.smoothTransition.continuous.measurable.comp
        (show Measurable (fun s : ℝ => (s-a i+w t)/w t) by fun_prop)
    have mp (i : Fin n) : Measurable (fun x : UnitSphere b => (inner (X i:E b) (x:E b):ℝ)) := by fun_prop
    exact closed_cap_limit (X:=UnitSphere b) volume.toSphere (fun i x => inner (X i:E b) (x:E b)) mp
      a w lim (fun t i => capStep (a i) (w t)) mstep (fun _ _ _ => capStep_range _ _ _)
      (fun t i s hs => (capStep_endpoints (a i) (hw t) s).1 hs)
      (fun t i s hs => (capStep_endpoints (a i) (hw t) s).2 hs.le)
  exact le_of_tendsto_of_tendsto' (conv Q) (conv P) (fun t => soft_surface hb count P Q ord a (hw t))

private theorem spherical_open {b n : ℕ} [NeZero n] (hb : 2≤b) (count : n≤b+3)
    (P Q : Config b (Fin n)) (ord : ∀ i j, gram Q i j ≤ gram P i j) (a : Fin n → ℝ) :
    volume.toSphere.real (openIntersection Q a) ≤ volume.toSphere.real (openIntersection P a) := by
  let w := fun t : ℕ => 1/((t:ℝ)+1)
  have hw (t : ℕ) : 0<w t := by unfold w; positivity
  have lim : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let C := fun (X : Config b (Fin n)) (t : ℕ) => closedIntersection X (fun i => a i+w t)
  have mono (X : Config b (Fin n)) : Monotone (C X) := by
    intro s t hst x hx i
    have dec : w t ≤ w s := by apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hst 1
    exact (add_le_add_left dec _).trans (hx i)
  have eq (X : Config b (Fin n)) : openIntersection X a = ⋃ t, C X t := by
    ext x
    constructor
    · intro hx
      have ev : ∀ᶠ t in atTop, ∀ i, w t < inner (X i:E b) (x:E b)-a i :=
        eventually_all.mpr (fun i => lim.eventually_lt_const (sub_pos.mpr (hx i)))
      obtain ⟨t,ht⟩ := ev.exists
      refine mem_iUnion.mpr ⟨t,fun i => ?_⟩
      change a i + w t ≤ inner (X i:E b) (x:E b)
      linarith only [ht i]
    · intro hx i
      obtain ⟨t,ht⟩ := mem_iUnion.mp hx
      have bound : a i+w t ≤ inner (X i:E b) (x:E b) := ht i
      change a i < inner (X i:E b) (x:E b)
      linarith only [bound,hw t]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
  rw [eq,eq,(mono Q).measure_iUnion,(mono P).measure_iUnion]
  apply iSup_mono
  intro t
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (spherical_intersection hb count P Q ord (fun i => a i+w t))

private def antipodes {b n : ℕ} (P : Config b (Fin n)) : Config b (Fin n) :=
  fun i => ⟨-(P i:E b),by simp [mem_sphere]⟩

def geodesicDistance {b : ℕ} (p q : UnitSphere b) : ℝ := Real.arccos (inner (p:E b) (q:E b))
def geodesicBall {b : ℕ} (p : UnitSphere b) (r : ℝ) : Set (UnitSphere b) :=
  {x | geodesicDistance p x ≤ r}

private theorem cos_distance {b : ℕ} (p q : UnitSphere b) :
    Real.cos (geodesicDistance p q) = inner (p:E b) (q:E b) := by
  have h : |(inner (p:E b) (q:E b):ℝ)| ≤ 1 := by simpa using abs_real_inner_le_norm (p:E b) (q:E b)
  exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2

private theorem ball_iff {b : ℕ} (p x : UnitSphere b) (r : ℝ) (hr : 0≤r) :
    x ∈ geodesicBall p r ↔ Real.cos (min r Real.pi) ≤ inner (p:E b) (x:E b) := by
  have hd : geodesicDistance p x ∈ Icc (0:ℝ) Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have mid : min r Real.pi ∈ Icc (0:ℝ) Real.pi := ⟨le_min hr Real.pi_pos.le,min_le_right _ _⟩
  change geodesicDistance p x ≤ r ↔ _
  rw [← cos_distance p x,Real.strictAntiOn_cos.le_iff_le mid hd]
  exact ⟨fun h => le_min h hd.2,fun h => h.trans (min_le_left _ _)⟩

/-- Kneser–Poulsen on Sᵈ for 1 ≤ n ≤ d+4, d ≥ 1, with arbitrary individually
fixed nonnegative geodesic radii. The two real numbers compared are the
canonical surface measures of the actual unions and intersections of balls. -/
theorem spherical_kneser_poulsen {d n : ℕ} [NeZero n] (hd : 1≤d) (count : n≤d+4)
    (P Q : Config (d+1) (Fin n)) (r : Fin n → ℝ) (hr : ∀ i, 0≤r i)
    (expands : ∀ i j, geodesicDistance (P i) (P j) ≤ geodesicDistance (Q i) (Q j)) :
    volume.toSphere.real (⋃ i, geodesicBall (P i) (r i)) ≤ volume.toSphere.real (⋃ i, geodesicBall (Q i) (r i)) ∧
    volume.toSphere.real (⋂ i, geodesicBall (Q i) (r i)) ≤ volume.toSphere.real (⋂ i, geodesicBall (P i) (r i)) := by
  classical
  let a := fun i => Real.cos (min (r i) Real.pi)
  have ord (i j : Fin n) : gram Q i j ≤ gram P i j := by
    change (inner (Q i:E (d+1)) (Q j:E (d+1)):ℝ) ≤ inner (P i:E (d+1)) (P j:E (d+1))
    rw [← cos_distance,← cos_distance]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _) (expands i j)
  have inter (X : Config (d+1) (Fin n)) : (⋂ i,geodesicBall (X i) (r i))=closedIntersection X a := by
    ext x; simp only [mem_iInter,closedIntersection,mem_setOf_eq,ball_iff _ _ _ (hr _),a]
  have union_compl (X : Config (d+1) (Fin n)) :
      (⋃ i,geodesicBall (X i) (r i))=(openIntersection (antipodes X) (fun i => -a i))ᶜ := by
    ext x
    simp only [mem_iUnion,ball_iff _ _ _ (hr _),mem_compl_iff,openIntersection,mem_setOf_eq,
      antipodes,inner_neg_left,neg_lt_neg_iff,not_forall,not_lt,a]
  constructor
  · rw [union_compl,union_compl,measureReal_compl (open_measurable _ _),measureReal_compl (open_measurable _ _)]
    apply sub_le_sub_left
    apply spherical_open (by omega) count
    intro i j
    simpa only [gram,antipodes,inner_neg_left,inner_neg_right,neg_neg] using ord i j
  · rw [inter,inter]
    exact spherical_intersection (by omega) count P Q ord a

#print axioms spherical_intersection
#print axioms spherical_kneser_poulsen
end CurvedKP.Endpoint
