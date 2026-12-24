module
public import RepulsiveChaos.Step.Exterior.Inst
public import RepulsiveChaos.Step.Exterior.Asym
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- GT3: the existing conditional-ball count event controls every dyadic
closed ball up to radius one, enlarging the open test ball by a factor 4. -/
theorem neighbour_counts (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a₀ c₀ : ℝ) (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a₀ 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ (i : Fin N) (k : ℕ),
        c₀*spacingD N*2^k ≤ 1 →
        ((Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1-(Z j).1‖ ≤ c₀*spacingD N*2^k)).card:ℝ) ≤
          C*((N:ℝ)*(c₀*spacingD N*2^k)^3+likelihoodScale δ N) := by
  obtain ⟨N₀,hN₀⟩ := asym_params δ c₀ T hδ hδ' hc₀
  let C := 1+64*Real.exp 2*max (rhoBound Cdata cdata) 0*ballVol+(a₀+6)
  have hC : 0 < C := by dsimp [C]; have hh := ballVol_nonneg; positivity
  refine ⟨C,hC,N₀,?_⟩
  intro f hf N hN hN2 t ht
  obtain ⟨_,_,_,hp2,hlog6,hNr,_,_,hLN,_⟩ := hN₀ N hN
  let p := likelihoodScale δ N
  let r := c₀*spacingD N
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0 < p := by linarith
  have hr : 0 < r := by unfold r spacingD; positivity
  have hNr4 : 4 ≤ (N:ℝ)*r := by unfold r; linarith
  have hLN1 : Real.log ((N:ℝ)+1) ≤ p :=
    (Real.log_le_log (by positivity) (by linarith)).trans hlog6
  have hlogp : Real.log ((N:ℝ)*((N:ℝ)+1)) ≤ 2*p := by
    rw [Real.log_mul hNp.ne' (by positivity)]
    linarith
  let P₀ := (a₀+2)*p+Real.log ((N:ℝ)*((N:ℝ)+1))
  have hP₀ : 0 < P₀ := by
    have h1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    exact add_pos_of_pos_of_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨G,hGm,hGp,hG⟩ := count_good_event hf (stop_padded hf ht) hN2 hr.le N hP₀
  refine ⟨G,⟨hGm,?_⟩,?_⟩
  · have hprod : productLaw f t N = Measure.pi (fun _ : Fin N => phaseLaw f t) := rfl
    rw [hprod,one_mul]
    refine hGp.trans ((count_prob N N (by omega) p a₀ hp.le ha₀.le).trans ?_)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  · intro Z hZ i k hk
    have hk' : k<N := by
      by_contra! hh
      have hpow : (2:ℝ)^N ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hh
      have hpowN : (N:ℝ) < (2:ℝ)^N := by exact_mod_cast nat_lt_two_pow' N
      have hz := mul_lt_mul_of_pos_right hpowN hr
      have hw := (mul_le_mul_of_nonneg_right hpow hr.le)
      change r*2^k ≤ 1 at hk
      nlinarith
    let S := Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1-(Z j).1‖ ≤ r*2^k)
    let U := Finset.univ.filter (fun j : Fin N => j ≠ i ∧ ‖(Z i).1-(Z j).1‖ < 2^(k+2)*r)
    have hsub : S ⊆ U := by
      intro j hj
      have hh := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hh.1,hh.2.1,hh.2.2.trans_lt ?_⟩
      rw [pow_add,pow_two]
      nlinarith [show 0 < r*(2:ℝ)^k by positivity]
    have hcard : (S.card:ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card hsub
    have hb := hG Z hZ i k hk'
    change (U.card:ℝ) ≤ _ at hb
    change (S.card:ℝ) ≤ C*((N:ℝ)*(r*2^k)^3+p)
    refine hcard.trans (hb.trans ?_)
    have hmean : 0 ≤ Real.exp 2*rhoBound Cdata cdata*ballVol := by
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (rhoBound_nonneg hf.C_pos.le)) ballVol_nonneg
    have hmean' : 0 ≤ Real.exp 2*max (rhoBound Cdata cdata) 0*ballVol := by have := ballVol_nonneg; positivity
    have heq : max (rhoBound Cdata cdata) 0=rhoBound Cdata cdata := max_eq_left (rhoBound_nonneg hf.C_pos.le)
    unfold C
    rw [heq]
    have hlog : P₀ ≤ (a₀+4)*p := by unfold P₀; linarith
    have hx : 0 ≤ (N:ℝ)*(r*2^k)^3 := by positivity
    have he : (2^(k+2)*r)^3 = 64*(r*2^k)^3 := by rw [pow_add]; norm_num; ring
    rw [he]
    change 1+Real.exp 2*((N:ℝ)*(rhoBound Cdata cdata*(64*(r*2^k)^3*ballVol)))/1+Real.log N+P₀ ≤ _
    nlinarith [mul_nonneg hmean hp.le,mul_nonneg (show 0 ≤ a₀+7 by linarith) hx]

end RepulsiveChaos.StepRest
