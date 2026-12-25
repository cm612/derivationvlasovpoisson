module

public import ChaosF.Section7.Proofs.PthMultBudget
public import ChaosF.Section7.Proofs.PthMultFixed
public import ChaosF.Section7.Proofs.PthLargeWork
public import ChaosF.Section7.Proofs.PthShiftSmall
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section6.Proofs.ProbeNearIdentity

/-! # Multiplier excess on regular pairs (L8380–8445) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_mult_excess (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ c _ S =>
    ∃ Q : Fin N → Fin N → Prop, (∀ i j, Q i j → Q j i) ∧ Cheap F L Z U Λ₂ c S Q ∧ ∀ back, ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ¬ Q i j ∧ RegPair F L Z K c' S i j),
      (mu F L Z back i j - min (mu F L Z false i j) (mu F L Z true i j)) * min (mk F L Z false i j) (mk F L Z true i j) * |pairWork F L Z U back i j| ≤ Λ₂ * (L.I.P * sStar2 F.E N) + tiny L c := by
  intro c₀ Cl ml m₁ hc₀
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨K₀,c₂,hc₂,hstep⟩ := pth_shift_small P Bs T pad Cf cf χ hP hχ c₀ Cl ml m₁ hc₀
  refine ⟨K₀,min c₂ ((1/8)/G),lt_min hc₂ (by positivity),?_⟩
  intro K hK e he
  have hg : G * e ≤ 1/8 := by
    rw [mul_comm]
    exact (le_div_iff₀ hG).mp (he.2.trans (min_le_right _ _))
  obtain ⟨κ₀,Ct₀,mt₀,htest⟩ := hstep K hK e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  refine ⟨max κ₀ 2,max Ct₀ 256,mt₀,?_⟩
  intro κ hκ Ct hCt mt hmt c₁ C₁ m₂ hc₁
  obtain ⟨_,cq,_,hcq,_,Nq,hQ⟩ := htest κ ((le_max_left _ _).trans hκ) Ct
    ((le_max_left _ _).trans hCt) mt hmt c₁ C₁ m₂ hc₁
  let A := 224 * (2 + max 0 (Bs 0)) * (4 * |Cf|)
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨Na,ha⟩ := pth_mult_budget A Cf C₁ m₂ hA
  obtain ⟨Nr,hr⟩ := cap_small_power cq (1/32) hcq (by norm_num)
  obtain ⟨Ns,hs⟩ := pth_work_scales Cf
  have hk : 2 ≤ κ := (le_max_right _ _).trans hκ
  obtain ⟨Nk,hprobe⟩ := probe_scales Cf κ (by linarith) Bs
  obtain ⟨Nt,htube⟩ := pth_mult_tube_scales Cf
  refine ⟨1 + 128 * A * (1 + |Cf|) * |C₁|^3,1/100,by positivity,by norm_num,
    1 + m₂*3,Na+Nr+Ns+Nk+Nt+Nq,?_⟩
  intro F N L Z U S₀ S hN hF h
  have hn := (hF false).two
  have hl := st_logScale_one hn
  have hl' := zero_le_one.trans hl
  have hh := (pth_regular_flow_scales hn L h.ok.level).1
  have hP₀ := (show 0 < likelihoodScale N by unfold likelihoodScale; positivity).trans_le h.ok.allow.1
  have hΛ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.missing) hP₀
  have hCt' : 256 ≤ Ct := (le_max_right _ _).trans hCt
  have ht : 256 ≤ Ct * logScale N^mt :=
    hCt'.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl))
  obtain ⟨hy,hy',hu,hrg,hug,hCf⟩ := htube N (by omega) hn
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  refine ⟨fun _ _ => False,fun _ _ h' => h',?_,?_⟩
  · intro b
    simp only [Finset.filter_false,Finset.sum_empty,Finset.sum_const_zero]
    have hp := hP₀.le
    unfold tiny likelihoodScale sStar2 charge Env.ε coreRadius
    positivity
  · intro b
    have hq := hQ F N L Z U S₀ S (by omega) hF h
    obtain ⟨hsmall,_,hR'⟩ := hs N (by omega) hn
    have hr' := hr N (by omega)
    have hkρ := (hprobe N (by omega) hn).2.2.1
    refine le_trans (le_of_eq ?_) ((pth_mult_fixed F L Z U P Bs T pad Cf cf hn hF h hP hh hΛ K e he.1.le hg ht hk hkρ
      _ _ (le_trans (by linarith) hy) hy' hu (pth_mult_tube_scale hn) hrg hug hCf A hA b ?_ ?_).trans
      (ha N (by omega) hn L h.ok.level hP₀.le hΛ F.E))
    · simp only [pth_total, pth_mult_cost, Finset.sum_filter, not_false_eq_true, true_and]
    · intro i hi j hj hij
      exact pth_large_work F L Z U P Bs T pad Cf cf _ κ cq hP hn hF h.ok h.sol
        hk hr' hsmall hR' b i j hij (hq i hi j hj hij)
    · intro i hi j hj hij hμ t ht'
      obtain ⟨_,_,_,hq'⟩ := hq i hi j hj hij hμ
      have hρ : 0 ≤ scRho N := Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact (hq' t ht').2.1.trans (mul_le_of_le_one_left hρ (hr'.trans (by norm_num)))

end ChaosF.Proofs
