module

public import RieszChaos.Proofs.BeMomentsPair

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory ProbabilityTheory Finset
set_option backward.isDefEq.respectTransparency false

/-- Exact single-mark variance of the independent product sample. -/
theorem mid_single_moment {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} {J : X→ℝ} (hm : Measurable J) {B : ℝ} (hB : 0≤B)
    (hb : ∀ x,|J x|≤B) (hJ : ∫ x,J x ∂μ=0) :
    ∫ Z : Fin N→X,(∑ j,J (Z j))^2 ∂(Measure.pi fun _ : Fin N=>μ) =
      (N:ℝ)*(∫ x,J x^2 ∂μ) := by
  let ρ := Measure.pi fun _ : Fin N=>μ
  have hJint : Integrable J μ := (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hb x)
  have hprod (i j : Fin N) : Integrable (fun Z : Fin N→X=>J (Z i)*J (Z j)) ρ := by
    refine (integrable_const (B*B)).mono'
      (((hm.comp (measurable_pi_apply i)).mul (hm.comp (measurable_pi_apply j))).aestronglyMeasurable) (ae_of_all _ fun Z=>?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hB
  have hcross (i j : Fin N) : (∫ Z : Fin N→X,J (Z i)*J (Z j) ∂ρ)=
      if i=j then ∫ x,J x^2 ∂μ else 0 := by
    by_cases hij : i=j
    · subst j
      rw [if_pos rfl]
      have H := measurePreserving_eval (fun _ : Fin N=>μ) i
      have hmeas : Measurable (fun x=>J x^2) := hm.pow_const 2
      rw [←H.map_eq,integral_map (measurable_pi_apply i).aemeasurable hmeas.aestronglyMeasurable]
      congr 1
      funext Z
      ring
    · rw [if_neg hij]
      have H := be_integral_pair (μ:=μ) hij (G:=fun p : X×X=>J p.1*J p.2)
        ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
      change (∫ Z : Fin N→X,J (Z i)*J (Z j) ∂ρ) = 0
      rw [H,integral_prod_mul,hJ,mul_zero]
  change (∫ Z : Fin N→X,(∑ j,J (Z j))^2 ∂ρ)=_
  simp_rw [sq,Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hprod i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hprod _ j),hcross]
  simp [Finset.sum_ite_eq,sq]

end RieszChaos.ProofsB
