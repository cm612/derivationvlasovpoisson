module

public import ChaosF.Section9.Proofs.LngAPartnerCount
public import ChaosF.Section9.Proofs.LngAPartnerPay
public import ChaosF.Section9.Proofs.LngAVelScale

/-! # Partner visits on the same sample -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_partner_visit (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → PartnerVisit P D := by
  by_cases hpos : 0 < pad ∧ 0 < Cf ∧ 0 < cf
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro P _ _ _ _ f hf
    exact (hpos ⟨hf.pad_pos, hf.C_pos, hf.c_pos⟩).elim
  obtain ⟨hpad, hCf, hcf⟩ := hpos
  obtain ⟨M, hM0, hM⟩ := vp_vel_lint cf hcf
  let Cv := lngA_visit_coeff Cf M
  have hCv : 0 < Cv := (lngA_visit_constant hCf.le hM0).1
  obtain ⟨NH, hNH⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨C,hC,Cs,hCs,N₁,h₁⟩ := lngA_partner_count T pad Cf cf a ha m₀ (m+1) (κ/4) (by positivity)
  obtain ⟨N₂,h₂⟩ := lngA_partner_scale κ Cs Cv (sp_meet_C Cf) hκ hCs hCv (sp_meet_C_pos Cf)
  obtain ⟨N₃,h₃⟩ := lngA_vel_scale Cf Cv κ hCv hκ
  refine ⟨3*C,by positivity,NH+N₁+N₂+N₃,?_⟩
  intro P _ hm hk hPC f hf φ hφ N hn hN t₀ ht
  obtain ⟨hH4,hHsmall,hH1,hHpad,hHg⟩ := hNH N (by omega) hN
  have hscale := h₂ N (by omega) hN
  obtain ⟨_,hlog,_⟩ := h₃ N (by omega) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hNr
  let H := sc xT N
  have hH : 0 < H := Real.rpow_pos_of_pos hn' _
  have hpad2 : 2 * H < pad := by unfold H; linarith only [hH4,hpad]
  let K := (N : ℝ) ^ (κ / 20)
  have hK : 1 ≤ K := Real.one_le_rpow hNr (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hk]
  let Γ := lngA_partner_grid φ t₀ N m
  let A (s : Finset (VisitTest ⊕ ℝ ⊕ ℝ)) := {z | ∃ τ ∈ s.toLeft, ∃ u, τ.Hit φ t₀ (K+1) u z}
  let R := lngA_partner_rel φ t₀ H K
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨G,hG,hcount⟩ := h₁ f hf φ hφ N (by omega) hN hpad2 t₀ ht _ Γ
    (lngA_partner_card φ t₀ N m hN) A R
  refine ⟨G,hG,?_⟩
  intro Z hZ D hDφ hDt hDz hsize L y V hL hpoly hV hy F hF hw
  obtain ⟨σ,hσ,hcard,hmean,hhit⟩ := lngA_long_grid_mean hf hN P D (by rwa [hDφ])
    (by rwa [hDt]) hH1 hHpad hHg L hL
  rw [hDφ,hDt,hm] at hσ
  rw [hm] at hpoly
  have hVp : 0 < V := (Real.rpow_pos_of_pos hn' _).trans_le (hpoly V (by simp))
  have hyp : 0 < y := (Real.rpow_pos_of_pos hn' _).trans_le (hpoly y (by simp))
  have hy1 := hy.trans ((mul_le_of_le_one_right hH.le hV).trans
    (show H ≤ 1 by unfold H; linarith only [hH1]))
  obtain ⟨r,hr,hyr,hry⟩ := lngA_round_radius (m := m) hN (r := y) ⟨hpoly y (by simp),hy1⟩
  obtain ⟨U,hU,hVU,hUV⟩ := lngA_round_radius (m := m) hN (r := V) ⟨hpoly V (by simp),hV⟩
  have hr0 := hyp.trans_le hyr
  have hU0 := hVp.trans_le hVU
  let s := σ.disjSum (({r} : Finset ℝ).disjSum {U})
  have hs : s ⊆ Γ := Finset.disjSum_mono hσ (Finset.disjSum_mono
    (Finset.singleton_subset_iff.mpr hr) (Finset.singleton_subset_iff.mpr hU))
  have heq : R s = lngA_rel φ t₀ H (K*r) (2*K*U) := lngA_partner_rel_eq _ _ _ _ _ _ _
  have hmeas : MeasurableSet (R s) := by
    rw [heq]
    exact lngA_meet_measurable T pad f φ hφ hpad hf.T_pos t₀ ht N hpad2 _ _
  let b := sp_meet_C Cf * H * (K*r)^2 * (2*K*U)^4
  have hb : 0 ≤ b := by have := sp_meet_C_pos Cf; unfold b; positivity
  have hcost (z) : ν {w | (z,w) ∈ R s} ≤ ENNReal.ofReal b := by
    rw [heq]
    have hrad : K*r ≤ 2*K*U*H := by
      have hl : r ≤ 2 * (H * U) := hry.trans (mul_le_mul_of_nonneg_left
        (hy.trans (mul_le_mul_of_nonneg_left hVU hH.le)) (by norm_num))
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ K)).trans_eq (by ring)
    refine (measure_mono ?_).trans (lngA_meet_main T pad Cf cf f hf φ hφ N (by omega)
      (by linarith only [hH4,hpad]) t₀ ht (K*r) (2*K*U) (by positivity) hrad z)
    rintro w ⟨u,hu,hx,hv⟩
    exact ⟨u,hu,by rwa [norm_sub_rev],by rwa [norm_sub_rev]⟩
  have hrel (e) (he : e ∈ F) : ¬ Sec D e.1 ∧ Z e.1 ∈ A s ∧ (Z e.1,Z e.2) ∈ R s := by
    obtain ⟨ho,⟨τ,hτ,u,hu⟩,hmt⟩ := hw e he
    refine ⟨ho,?_,?_⟩
    · obtain ⟨γ,hγ,hγ'⟩ := hhit τ hτ
      have hz := hγ' u (D.γ 0 e.1) hu
      rw [hDφ,hDt,hPK,hDz] at hz
      exact ⟨γ,by simpa only [s,Finset.toLeft_disjSum] using hγ,u,hz⟩
    · rw [heq]
      unfold Meets Block.bar at hmt
      rw [hDφ,hDt,hPK,hDz] at hmt
      obtain ⟨v,hv,hx,hw'⟩ := hmt
      exact ⟨v,hv,hx.trans (mul_le_mul_of_nonneg_left hyr (by positivity)),
        hw'.trans (mul_le_mul (by linarith only [hK] : K ≤ 2*K) hVU hVp.le (by positivity))⟩
  have hc := hcount Z hZ D hDφ hDt hDz hsize s hs hmeas b hb hcost F hF hrel
  have hmσ : 0 ≤ ∑ τ ∈ σ, τ.mean := by
    refine Finset.sum_nonneg fun τ hτ => ?_
    obtain ⟨hl,hu,_⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok (hσ hτ))
    exact vp_mean_nonneg τ hl hu.le
  have hmL : 0 ≤ ∑ τ ∈ L, τ.mean := by linarith only [hmσ,hmean]
  let p := (ν (A s)).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hmass : p ≤ Cv * K^4 * (128 * ∑ τ ∈ L, τ.mean) := by
    have h : ν (A s) ≤ ENNReal.ofReal (Cv * K^4 * (128 * ∑ τ ∈ L, τ.mean)) := by
      simp only [A,s,Finset.toLeft_disjSum]
      exact (lngA_visit_grid_mass hf hφ ht hH4 hHsmall hK hM0 hM hN σ hσ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmean (by positivity)))
    have hp' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity)] at hp'
    exact hp'
  have hρ : 0 ≤ sc xrho N := Real.rpow_nonneg hn'.le _
  have hq := hscale p ((N : ℝ)^2 * (p*b)) 1 _ H y V r U hmL hH.le zero_le_one hp
    hyp.le hVp.le hr0.le hU0.le hry hUV hmass
    (by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) hCs)
  rw [one_mul] at hq
  have hq' := hscale p _ (sc xrho N) _ H y V r U hmL hH.le hρ hp
    hyp.le hVp.le hr0.le hU0.le hry hUV hmass le_rfl
  constructor
  · exact lngA_partner_pay hk hC hPC hlog hcard (by unfold sc; positivity) hc.1 hq
  intro hsec
  exact lngA_partner_pay hk hC hPC hlog hcard (by unfold sc; positivity) (hc.2 hsec) hq'

end ChaosF.Proofs
