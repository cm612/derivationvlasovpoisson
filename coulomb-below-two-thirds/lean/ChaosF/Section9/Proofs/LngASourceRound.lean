module

public import ChaosF.Section9.Proofs.LngASourceApprox
public import ChaosF.Section9.Proofs.LngASourceCode

/-! # Simultaneous rounding of the second list, encounter width and time gap -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

theorem lngA_source_round {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T)
    (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad)
    (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21)
    (hK : 1 ≤ P.Lv N) (hsmall : (P.Lv N + 1) * (N : ℝ)^(-P.κ) ≤ 1 / 16)
    (L : Finset VisitTest) (y d : ℝ)
    (hy : (N : ℝ)^(-(P.m : ℝ)) ≤ y) (hd : (N : ℝ)^(-(P.m : ℝ)) ≤ d)
    (hyd : y ≤ (N : ℝ)^(-P.κ) * d) (hd1 : d ≤ 1)
    (hL : ∀ τ ∈ L, LOk P D τ ∧ τ.B / τ.U ≤ (N : ℝ)^(-P.κ) * d) :
    let H := sc xT N
    let K := P.Lv N
    let R := vc_rgrid (vc_eps N P.m) 1 (vc_nn N P.m)
    ∃ σ ⊆ lngA_long_grid D.φ D.t₀ H N P.m, ∃ r ∈ R, ∃ e ∈ R,
      σ.card ≤ L.card ∧ (∀ γ ∈ σ, γ.B / γ.U ≤ e/2) ∧
      (∑ γ ∈ σ, cost γ) ≤ 16 * ∑ τ ∈ L, cost τ ∧
      0 < r ∧ r ≤ 2*y ∧ 0 < d ∧ d ≤ e ∧ (K+1)*r ≤ (e/2)/4 ∧
      lngA_source_rel D.φ D.t₀ H K y d L ⊆ lngA_source_rel D.φ D.t₀ H (K+1) r (e/2) σ := by
  intro H K R
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hy0 := (Real.rpow_pos_of_pos hn _).trans_le hy
  have hd0 := (Real.rpow_pos_of_pos hn _).trans_le hd
  have hl : (N : ℝ)^(-P.κ) ≤ 1/16 :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ (N : ℝ)^(-P.κ))
      (by linarith only [hK] : 1 ≤ P.Lv N + 1)).trans hsmall
  have hld : (N : ℝ)^(-P.κ)*d ≤ d/16 := by
    linarith only [mul_le_mul_of_nonneg_right hl hd0.le]
  have hy1 : y ≤ 1 := by linarith only [hyd,hld,hd1]
  obtain ⟨r,hr,hyr,hry⟩ := lngA_round_radius hN (m := P.m) (r := y) ⟨hy,hy1⟩
  obtain ⟨e,he,hde,hed⟩ := lngA_round_radius hN (m := P.m) (r := d) ⟨hd,hd1⟩
  obtain ⟨σ,hσ,hmesh,hcard,hcost,hhit⟩ := lngA_source_approx hf hN P D hφ ht hH1 hHpad hHg L
    (fun τ hτ => (hL τ hτ).1) (e/2)
    (fun τ hτ => (hL τ hτ).2.trans (by linarith only [hld,hde,hd0]))
  refine ⟨σ,hσ,r,hr,e,he,hcard,hmesh,hcost,hy0.trans_le hyr,hry,hd0,hde,?_,?_⟩
  · have hk' : 0 ≤ K+1 := by unfold K; linarith only [hK]
    have hu := mul_le_mul_of_nonneg_left (hry.trans (mul_le_mul_of_nonneg_left hyd
      (by norm_num : (0 : ℝ) ≤ 2))) hk'
    unfold K at *
    linarith only [hu,hde,mul_le_mul_of_nonneg_right hsmall hd0.le]
  rintro p ⟨τ,hτ,u',u,hgap,h₁,h₂,h₃,h₄⟩
  obtain ⟨γ,hγ,hγ'⟩ := hhit τ hτ
  have hk' : 0 ≤ K+1 := by unfold K; linarith only [hK]
  exact ⟨γ,hγ,u',u,by linarith only [hgap,hed],hγ' u' _ h₁,h₂,
    h₃.trans (mul_le_mul (by linarith : K ≤ K+1) hyr hy0.le hk'),by linarith only [h₄]⟩

end ChaosF.Proofs
