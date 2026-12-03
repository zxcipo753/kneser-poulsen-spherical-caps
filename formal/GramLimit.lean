import RigidConfigurations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace Topology
namespace CurvedKP
namespace Endpoint

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Config (m : ℕ) (ι : Type*) := ι → sphere (0:E m) 1

def gram {m : ℕ} {ι : Type*} (p : Config m ι) (i j : ι) : ℝ := inner (p i : E m) (p j : E m)

def profile {m : ℕ} {ι : Type*} [Fintype ι] (g : ℝ → ℝ) (h : ι → ℝ → ℝ) (p : Config m ι) :=
  ∫ x : E m, g (‖x‖^2)*∏ i, h i (inner (p i:E m) x)

/-- The actual smoothed shell functional factors continuously through the
space of realizable spherical Grams, including every singular endpoint. -/
theorem shell_gram_continuous {m : ℕ} {ι : Type*} [Fintype ι]
    (g : ℝ → ℝ) (cg : Continuous g) (ig : Integrable (fun x : E m => g (‖x‖^2)))
    (h : ι → ℝ → ℝ) (ch : ∀ i, Continuous (h i)) (bh : ∀ i s, |h i s|≤1) :
    ∃ J : range (gram (m:=m) (ι:=ι)) → ℝ, Continuous J ∧
      ∀ p, J ⟨gram p,p,rfl⟩ = profile g h p := by
  let G := gram (m:=m) (ι:=ι)
  let F := profile (m:=m) g h
  have contG : Continuous G := by
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    exact (continuous_subtype_val.comp (continuous_apply i)).inner
      (continuous_subtype_val.comp (continuous_apply j))
  have contF : Continuous F := by
    apply continuous_of_dominated (bound:=fun x : E m => ‖g (‖x‖^2)‖)
    · intro p
      exact (show Continuous (fun x : E m => g (‖x‖^2)*∏ i, h i (inner (p i:E m) x)) by fun_prop).aestronglyMeasurable
    · intro p
      apply ae_of_all
      intro x
      dsimp only
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rw [Real.norm_eq_abs,Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => bh i _)
    · exact ig.norm
    · apply ae_of_all
      intro x
      fun_prop (disch := assumption)
  have fiber (p q : Config m ι) (eq : G p=G q) : F p=F q := by
    obtain ⟨O,hO⟩ := SevenBallRigid.gram_orthogonal (fun i => (p i:E m)) (fun i => (q i:E m))
      (fun i j => congrFun (congrFun eq i) j)
    have changeVar := O.measurePreserving.integral_comp O.toMeasurableEquiv.measurableEmbedding
      (fun x : E m => g (‖x‖^2)*∏ i, h i (inner (q i:E m) x))
    change (∫ x : E m, g (‖x‖^2)*∏ i, h i (inner (p i:E m) x)) =
      ∫ x : E m, g (‖x‖^2)*∏ i, h i (inner (q i:E m) x)
    rw [← changeVar]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    simp only [O.norm_map,← hO,O.inner_map_map]
  let π : Config m ι → range G := fun p => ⟨G p,p,rfl⟩
  have quotient : IsQuotientMap π := IsQuotientMap.of_surjective_continuous
    (fun ⟨z,p,hp⟩ => ⟨p,Subtype.ext hp⟩) (contG.subtype_mk _)
  let J := fun z : range G => F (Classical.choose z.property)
  have rec (p : Config m ι) : J (π p) = F p := fiber _ _ (Classical.choose_spec (π p).property)
  exact ⟨J,quotient.continuous_iff.mpr (by simpa only [Function.comp_def,rec] using contF),rec⟩

#print axioms shell_gram_continuous
end Endpoint
end CurvedKP
