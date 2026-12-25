module

public import RieszChaos.ProofsB.Mid.MidChordBound
public import RieszChaos.ProofsB.Mid.MidSingleMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory ProbabilityTheory Finset
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- N6: exact centered vector variance on any subset of the independent
sample, including a set obtained by excluding the three fixed labels.
No maximum over labels or polynomial loss. -/
theorem mid_vector_subset_moment {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (S : Finset (Fin N)) (A : X→Pos) (hm : Measurable A) {B : ℝ} (hB : 0≤B)
    (hb : ∀ x,‖A x‖≤B) (hc : ∫ x,A x ∂μ=0) :
    ∫ Z : Fin N→X,‖∑ k∈S,A (Z k)‖^2 ∂(Measure.pi fun _ : Fin N=>μ) =
      (S.card:ℝ)*(∫ x,‖A x‖^2 ∂μ) := by
  let ρ := Measure.pi fun _ : Fin N=>μ
  have hAI : Integrable A μ := (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hprod (i j : Fin N) : Integrable (fun Z : Fin N→X=>inner ℝ (A (Z i)) (A (Z j))) ρ := by
    refine (integrable_const (B*B)).mono'
      (((hm.comp (measurable_pi_apply i)).inner (hm.comp (measurable_pi_apply j))).aestronglyMeasurable)
      (ae_of_all _ fun Z=>?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB)
  have hcross (i j : Fin N) : (∫ Z : Fin N→X,inner ℝ (A (Z i)) (A (Z j)) ∂ρ)=
      if i=j then ∫ x,‖A x‖^2 ∂μ else 0 := by
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl]
      have H := measurePreserving_eval (fun _ : Fin N=>μ) i
      have hmeas : Measurable (fun x=>‖A x‖^2) := hm.norm.pow_const 2
      simp_rw [real_inner_self_eq_norm_sq]
      rw [←H.map_eq,integral_map (measurable_pi_apply i).aemeasurable hmeas.aestronglyMeasurable]
    · rw [if_neg hij]
      have hG : Measurable (fun p : X×X=>inner ℝ (A p.1) (A p.2)) :=
        (hm.comp measurable_fst).inner (hm.comp measurable_snd)
      have hGI : Integrable (fun p : X×X=>inner ℝ (A p.1) (A p.2)) (μ.prod μ) := by
        refine (integrable_const (B*B)).mono' hG.aestronglyMeasurable (ae_of_all _ fun q=>?_)
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb _) (hb _) (norm_nonneg _) hB)
      rw [be_integral_pair (μ:=μ) hij hG,integral_prod _ hGI]
      simp_rw [integral_inner hAI,hc,inner_zero_right,integral_zero]
  change (∫ Z : Fin N→X,‖∑ k∈S,A (Z k)‖^2 ∂ρ)=_
  simp_rw [←real_inner_self_eq_norm_sq,sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hprod _ j),hcross]
  simp only [Finset.sum_ite_eq,Finset.mem_coe]
  rw [Finset.sum_congr rfl (fun i hi=>if_pos hi),sum_const,nsmul_eq_mul]
  simp only [real_inner_self_eq_norm_sq]

end RieszChaos.ProofsB
