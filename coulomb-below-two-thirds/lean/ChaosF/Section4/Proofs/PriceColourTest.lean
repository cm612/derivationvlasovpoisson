module
public import ChaosF.Section4.Proofs.PriceExteriorTests
public import ChaosF.Section4.Proofs.PriceImpulseScalars
public import ChaosF.Section4.Proofs.PriceColourSum

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

def priceFirst {N : ℕ} (c : Fin N → Bool) : Finset (Fin N) := univ.filter fun i => c i=true

noncomputable def priceColumn {N : ℕ} (U : Phase → Phase → ℝ) (A : (Fin N → Bool) → Config N → Fin N → ℝ)
    (c : Fin N → Bool) (D : Finset (Fin N)) (Z : Config N) (j : Fin N) : ℝ :=
  ∑ i∈Dᶜ.filter (fun i => c i=true),U (Z i) (Z j)*A c Z i

def priceColourBad {N : ℕ} (U : Phase → Phase → ℝ) (A : (Fin N → Bool) → Config N → Fin N → ℝ)
    (C₀ V H : ℝ) (c : Fin N → Bool) (D : Finset (Fin N)) : Set (Config N) :=
  {Z | (∑ i∈Dᶜ.filter (fun i => c i=true),A c Z i) ≤ C₀ ∧
      (∀ j∈Dᶜ.filter (fun j => c j=false),priceColumn U A c D Z j ≤ V) ∧
      H ≤ ∑ j∈Dᶜ.filter (fun j => c j=false),priceColumn U A c D Z j}

theorem price_colour_bad_meas {N : ℕ} (U : Phase → Phase → ℝ)
    (hU : Measurable (Function.uncurry U)) (A : (Fin N → Bool) → Config N → Fin N → ℝ)
    (hA : ∀ c i,Measurable (fun Z => A c Z i)) (C₀ V H : ℝ) (c : Fin N → Bool) (D : Finset (Fin N)) :
    MeasurableSet (priceColourBad U A C₀ V H c D) := by
  classical
  let I := Dᶜ.filter (fun j => c j=false)
  let J := Dᶜ.filter (fun i => c i=true)
  have hc (j : Fin N) : Measurable (fun Z => priceColumn U A c D Z j) := by
    unfold priceColumn
    apply Finset.measurable_sum
    intro i hi
    have hpair : Measurable (fun Z : Config N => U (Z i) (Z j)) :=
      hU.comp (show Measurable (fun Z : Config N => (Z i,Z j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
    exact hpair.mul (hA c i)
  change MeasurableSet ({Z : Config N | (∑ i∈J,A c Z i) ≤ C₀} ∩
    ({Z | ∀ j∈I,priceColumn U A c D Z j ≤ V} ∩ {Z | H ≤ ∑ j∈I,priceColumn U A c D Z j}))
  apply MeasurableSet.inter (measurableSet_le (Finset.measurable_sum _ fun i _ => hA c i) measurable_const)
  refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => hc j))
  have he : {Z : Config N | ∀ j∈I,priceColumn U A c D Z j ≤ V} =
      ⋂ j∈I,{Z : Config N | priceColumn U A c D Z j ≤ V} := by ext Z; simp
  rw [he]
  exact I.measurableSet_biInter fun j _ => measurableSet_le (hc j) measurable_const

/-- Uniform conditional test for all two-colour splittings and small
omission lists; the result is a bound on the exceptional fraction. -/
theorem price_colour_test {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (U : Phase → Phase → ℝ) (hU : Measurable (Function.uncurry U))
    (B m : ℝ) (hB : 0 ≤ B) (hm : 0 ≤ m) (hcap : ∀ z z',0 ≤ U z z' ∧ U z z' ≤ B)
    (hmean : ∀ z,∫ z',U z z' ∂μ ≤ m)
    (A : (Fin N → Bool) → Config N → Fin N → ℝ) (hA : ∀ c i,Measurable (fun Z => A c Z i))
    (hA0 : ∀ c Z i,0 ≤ A c Z i)
    (hdep : ∀ c Z Z', (∀ i∈priceFirst c,Z i=Z' i) → ∀ i∈priceFirst c,A c Z i=A c Z' i)
    (C₀ V : ℝ) (hC₀ : 0 ≤ C₀) (hV : 0 < V) (r : ℝ) (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let H := 2*(N:ℝ)*m*C₀+r*V
    ∃ G : Set (Config N), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (((2*(N+1):ℝ)^d)*Real.exp (-r)/ε) ∧
      ∀ Z∈G, (((univ : Finset (Fin N → Bool)).filter fun c => ∃ D : Finset (Fin N), D.card ≤ d ∧ Z∈priceColourBad U A C₀ V H c D).card:ℝ) < ε*(2:ℝ)^N := by
  classical
  let H := 2*(N:ℝ)*m*C₀+r*V
  apply price_union_colours (μ:=Measure.pi (fun _ : Fin N => μ)) N d (priceColourBad U A C₀ V H)
    (price_colour_bad_meas U hU A hA C₀ V H) (Real.exp (-r)) ε (Real.exp_pos _).le hε
  intro c D _
  let I := Dᶜ.filter (fun j => c j=false)
  let J := Dᶜ.filter (fun i => c i=true)
  have hIJ (i : Fin N) (hi : i∈J) : i∉I := by
    intro h'
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp h').2
    simp [h1] at h2
  have hdep' (Z Z' : Config N) (hz : ∀ i∉I,Z i=Z' i) (i : Fin N) (hi : i∈J) : A c Z i=A c Z' i := by
    refine hdep c Z Z' ?_ i ?_
    · intro k hk
      apply hz k
      intro hh
      have h1 := (mem_filter.mp hk).2
      have h2 := (mem_filter.mp hh).2
      simp [h1] at h2
    · exact (mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hi).2⟩ : i∈priceFirst c)
  refine (price_conditional_tail μ U hU B m hB hm hcap hmean I J hIJ (A c) (hA c) (hA0 c) hdep' C₀ V H hC₀ hV).trans (ENNReal.ofReal_le_ofReal ?_)
  apply Real.exp_le_exp.mpr
  unfold H
  have hcard : (I.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show I.card ≤ N from (Finset.card_le_univ I).trans_eq (Fintype.card_fin N))
  rw [←sub_div]
  apply (div_le_iff₀ hV).mpr
  nlinarith [mul_le_mul_of_nonneg_right hcard (mul_nonneg hm hC₀)]
end ChaosF.Proofs
