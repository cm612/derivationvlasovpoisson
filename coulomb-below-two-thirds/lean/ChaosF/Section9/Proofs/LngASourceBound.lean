module

public import ChaosF.Section9.Proofs.LngASourceRound
public import ChaosF.Section9.Proofs.LngASourceUnion

/-! # Cost of the rounded second list -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

lemma lngA_source_bound (C K H y r d e M M' : ℝ) (hc : 0 < C) (hk : 1 ≤ K)
    (hh : 0 ≤ H) (hr : 0 ≤ r) (hry : r ≤ 2*y) (hd : 0 < d) (hde : d ≤ e)
    (hm : 0 ≤ M') (hm' : M' ≤ 16 * M) :
    C * (K+1)^4 * (H * r^2 * M' / (e/2)^3) ≤
      (8192 * C) * K^4 * (H * y^2 * M / d^3) := by
  have he := hd.trans_le hde
  have hK := zero_lt_one.trans_le hk
  have hkp := pow_le_pow_left₀ (show 0 ≤ K+1 by positivity)
    (show K+1 ≤ 2*K by linarith) 4
  have h₀ : 0 ≤ M := by linarith
  have hden := pow_le_pow_left₀ (show 0 ≤ d/2 by positivity) (div_le_div_of_nonneg_right hde
    (by norm_num : (0 : ℝ) ≤ 2)) 3
  calc
    _ ≤ C * (2*K)^4 * (H * (2*y)^2 * (16*M) / (d/2)^3) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hkp hc.le) ?_ (by positivity) (by positivity)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans ?_
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hry 2) hh) hm' hm (by positivity))
        (by positivity)
    _ = _ := by ring

theorem lngA_source_ready (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      3 * sc xT N ≤ 1 → 3 * sc xT N < pad → max 1 Cf * (3 * sc xT N) ≤ 1/21 →
      ∀ (P : Pm) (D : Block N), D.φ = φ → D.t₀ = t₀ →
      1 ≤ P.Lv N → (P.Lv N + 1) * (N : ℝ)^(-P.κ) ≤ 1/16 →
      ∀ (L : Finset VisitTest) (y d : ℝ),
      (N : ℝ)^(-(P.m : ℝ)) ≤ y → (N : ℝ)^(-(P.m : ℝ)) ≤ d →
      y ≤ (N : ℝ)^(-P.κ) * d → d ≤ 1 →
      (∀ τ ∈ L, LOk P D τ ∧ τ.B / τ.U ≤ (N : ℝ)^(-P.κ) * d) →
      let H := sc xT N
      let K := P.Lv N
      let R := vc_rgrid (vc_eps N P.m) 1 (vc_nn N P.m)
      let q := H * y^2 * (∑ τ ∈ L, cost τ) / d^3
      0 ≤ q ∧ ∃ σ ⊆ lngA_long_grid φ t₀ H N P.m, ∃ r ∈ R, ∃ e ∈ R,
        σ.card ≤ L.card ∧
        let S := lngA_source_rel φ t₀ H (K+1) r (e/2) σ
        lngA_source_rel D.φ D.t₀ H K y d L ⊆ S ∧ MeasurableSet S ∧
        ∀ w, RepulsiveChaos.markLaw f t₀ {z | (w,z) ∈ S} ≤ ENNReal.ofReal (C*K^4*q) := by
  obtain ⟨C,hC,N₀,h₀⟩ := lngA_source_union T pad Cf cf
  refine ⟨8192*C,by positivity,N₀,?_⟩
  intro f hf φ hφ N hn hN t₀ ht hH1 hpad hHg P D hDφ hDt hk hsmall L y d hy hd hyd hd1 hL H K R q
  obtain ⟨σ,hσ,r,hr,e,he,hcard,hmesh,hcost,hr0,hry,hd0,hde,hrad,hsub⟩ :=
    lngA_source_round hf hN P D (by rwa [hDφ]) (by rwa [hDt]) hH1 hpad hHg hk hsmall
      L y d hy hd hyd hd1 hL
  rw [hDφ,hDt] at hσ hsub
  have hok (τ) (hτ : τ ∈ σ) := lngA_long_grid_mem_ok (hσ hτ)
  have hpos : 0 ≤ ∑ τ ∈ σ, cost τ := by
    refine Finset.sum_nonneg fun τ hτ => ?_
    obtain ⟨hl,hu,_⟩ := lngA_grid_ok_facts hN (hok τ hτ)
    unfold cost
    positivity
  have hH : 0 ≤ H := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hsum : 0 ≤ ∑ τ ∈ L, cost τ := by linarith only [hpos,hcost]
  refine ⟨by unfold q; positivity,σ,hσ,r,hr,e,he,hcard,?_,?_,?_⟩
  · rwa [hDφ,hDt]
  · exact lngA_source_meas hφ ht hN hpad _ _ _ _ hok
  intro w
  have he0 := hd0.trans_le hde
  exact (h₀ f hf φ hφ N hn hN t₀ ht (P.Lv N+1) (by linarith only [hk]) (P.m+1) σ hok
    r (e/2) hr0 (by positivity) hrad hmesh w).trans (ENNReal.ofReal_le_ofReal
      (lngA_source_bound _ _ _ _ _ _ _ _ _ hC hk hH hr0.le hry hd0 hde hpos hcost))

end ChaosF.Proofs
