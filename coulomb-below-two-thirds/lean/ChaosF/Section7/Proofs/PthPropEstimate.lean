module

public import ChaosF.Section7.Proofs.PthPropTerms
public import ChaosF.Section7.Proofs.PthPropPoint
public import ChaosF.Section7.Proofs.PthPropGain
public import ChaosF.Section7.Proofs.PthPropScale
public import ChaosF.Section7.Proofs.PthPropMatrixScale

/-! # Propagation on one shell by the five array tests -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set

variable {N : ℕ} {F : Pred} {L : Restart N} {Z : ℝ → Config N} {U : Fin N → ℝ → Pos}
  {κ K c' Λ c : ℝ} {S₀ S : Finset (Fin N)} {χ : ℝ → ℝ}

theorem pth_prop_estimate {Λ₁ C D d : ℝ} (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hl : L.Outer ∨ L.InnerL) (hc : 0 ≤ C) (hr : 1 ≤ D) (hΛ : Λ₁ ≤ D)
    (hdc : d ≤ c) (hd₁ : d ≤ 1/100) (b : Bool) (z : ℝ)
    (hz : z ∈ Icc (F.E.ε N) (scRho N))
    (h : ArrTests F L χ b (Z (L.I.from' b)) (yv F L Z U b) κ Λ Λ₁ c S₀ S)
    (hs : DevBound F L b (Z (L.I.from' b)) Λ S₀ (pth_prop_sl F L Z S₀))
    (href : ∀ i ∈ S, let X := Z (L.I.from' b)
      dvv F L Z i ≤ C * (extA F L χ b X i + matT F L b X L.I.d S₀ (dvv F L Z) i +
        ∑ l ∈ S₀.erase i, bn F L b X S₀ i l + pth_prop_miss F L Z χ S₀ i))
    (R : Fin N → Fin N → Prop) (hR : ∀ i j, R i j → R j i)
    (hp : ∀ i j, R i j → scRdir N ≤ L.I.pr F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j))
    (hsi : L.ℓ * pth_total S R (fun i j =>
      pth_W F L Z U κ b z i j * (pth_prop_miss F L Z χ S₀ i + pth_prop_miss F L Z χ S₀ j)) ≤
      tiny L d)
    (hth : scTau N * pth_total S R (fun i j => pth_W F L Z U κ b z i j *
      ∑ k ∈ (S.erase i).erase j, pth_prop_T F L Z b i k * pth_prop_miss F L Z χ S₀ k) ≤
      tiny L d) :
    pth_total S R (fun i j => pth_W F L Z U κ b z i j * pth_x_prop F L Z S b z i j) ≤
      26*C*D*tiny L d := by
  let X := Z (L.I.from' b)
  let B := bn F L b X S₀
  let A := fun i => ∑ l ∈ S₀.erase i, B i l
  let E := extA F L χ b X
  let M := matT F L b X L.I.d S₀ (pth_prop_sl F L Z S₀)
  let H := pth_prop_miss F L Z χ S₀
  let W := pth_W F L Z U κ b z
  let T := pth_prop_T F L Z b
  let V := fun i j => (S.erase i).erase j
  let J := fun i j k => ∑ l ∈ ((S₀.erase i).erase j).erase k, (B i l + B k l)
  let two := fun (f : Fin N → ℝ) i j => W i j * ∑ k ∈ V i j, T i k * (f i + f k)
  let near := fun i j => W i j * ∑ k ∈ V i j, T i k * J i j k
  let partner := fun i j => W i j * B i j * ∑ k ∈ V i j, T i k
  let rep := fun i j => W i j * ∑ k ∈ V i j, T i k * (B i k + B j k)
  let miss := fun i j => W i j * (H i + H j)
  let third := fun i j => W i j * ∑ k ∈ V i j, T i k * H k
  obtain ⟨hl₀,hlh,hls,hlt,_,_⟩ := pth_prop_time hN L hl
  have hh := hl₀.trans_le hlh
  have hτ := hl₀.trans_le hlt
  have hd : 0 < L.I.d := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rcases hl with h'|h' <;> rw [h'.2.1] <;> exact Real.rpow_pos_of_pos hn _
  have hz₀ : 0 < z := lt_of_lt_of_le
    (show 0 < F.E.ε N from Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _) hz.1
  have hw (i j) : 0 ≤ W i j := by unfold W pth_W Ww charge; split <;> positivity
  have hT (i j) : 0 ≤ T i j := pth_prop_T_nonneg F L Z b i j
  have hB (i j) : 0 ≤ B i j := pth_prop_bn_nonneg F L b X S₀ ht hh hN i j
  have hH (i) : 0 ≤ H i := pth_prop_miss_nonneg F L Z χ S₀ ht.order i
  have hM (i) : 0 ≤ M i := mul_nonneg (sq_nonneg _) (add_nonneg (hs.nonneg i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (pointwise_Bker_nonneg L.I ht hh hd b (X i) (X j))
      (add_nonneg (hs.nonneg i) (hs.nonneg j))))
  have hE (i) : 0 ≤ E i := by
    apply Real.sSup_nonneg
    rintro _ ⟨_,_,rfl⟩
    exact norm_nonneg _
  have htwo (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) (i j) : 0 ≤ two f i j :=
    mul_nonneg (hw i j) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hT i k) (add_nonneg (hf i) (hf k)))
  have hbound (i) (hi : i ∈ S) : dvv F L Z i ≤ C * (E i + M i + A i + H i) := by
    unfold M
    rw [pth_prop_mat_eq _ _ _ _ _ _ _ (h.sub hi)]
    exact href i hi
  rw [pth_prop_oriented F L Z U κ z b S R hR]
  refine (mul_le_mul_of_nonneg_left (pth_prop_graph S R (two (dvv F L Z)) (two E) (two M)
    near partner rep miss third C D ?_) (mul_nonneg (by norm_num) hl₀.le)).trans ?_
  · intro i hi j hj hij _
    have hk (k) (hkv : k ∈ V i j) : k ∈ S :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkv)
    refine pth_prop_point (V i j) i j (T i) E M A H (dvv F L Z) B (J i j) C (W i j) D hc
      (hw _ _) (fun k _ => hT i k) ?_ ⟨hH i,hH j⟩ (fun k _ => hB j k) ?_
      (fun k hkv => add_le_add (hbound i hi) (hbound k (hk k hkv)))
    · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hT i k)).trans
        ((h.tubes.row i hi).trans hΛ)
      exact fun k hkv => Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hkv)).1,Finset.mem_univ _⟩
    · intro k hkv
      exact pth_prop_near F L b X S₀ i j k (h.sub hi) (h.sub hj) (h.sub (hk k hkv)) hij
        (Finset.mem_erase.mp (Finset.mem_of_mem_erase hkv)).1.symm (Finset.mem_erase.mp hkv).1.symm
  · obtain ⟨hx,hz',hb⟩ := pth_prop_scale hN L hl
    have hy := pth_prop_matrix_scale hN L hl
    have hcost := pth_tiny_mono hN hh.le hd₁
    have hcost' := pth_tiny_mono hN hh.le hdc
    have htiny : 0 ≤ tiny L d := by unfold tiny likelihoodScale; positivity
    have hs₀ : 0 ≤ L.sq := Real.sqrt_nonneg _
    have hX : 0 ≤ (N:ℝ) * scTau N ^ 3 * L.sq := by positivity
    have hY : 0 ≤ (N:ℝ) * scTau N ^ 3 * (L.I.h ^ 3 * (charge N / L.I.d ^ 3) *
        (L.I.h + a0 L.I.d N)) := by
      unfold charge a0 scD likelihoodScale
      unfold charge
      positivity
    have hB₀ : 0 ≤ (N:ℝ) * scTau N * (charge N * scTau N + charge N * scTau N * L.I.h / scRf N) := by
      unfold charge scRf powScale
      positivity
    refine pth_prop_gain hl₀.le hls hlt hτ hc hr htiny (hx.trans hcost)
      (hy.trans (mul_le_mul_of_nonneg_left hcost (by norm_num))) (hz'.trans hcost)
      (hb.trans (mul_le_mul_of_nonneg_left hcost (by norm_num))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsi hth
    · exact (pth_prop_restrict S R _ (htwo E hE) (h.prop.ext z hz)).trans
        (mul_le_mul_of_nonneg_right hΛ hX)
    · exact (pth_prop_restrict S R _ (htwo M hM) (h.prop.mat z hz _ hs)).trans
        (add_le_add (mul_le_mul_of_nonneg_right hΛ hY) (div_le_div_of_nonneg_right hcost' hτ.le))
    · exact (pth_prop_restrict S R near (fun i j => mul_nonneg (hw i j)
        (Finset.sum_nonneg fun k _ => mul_nonneg (hT i k)
          (Finset.sum_nonneg fun l _ => add_nonneg (hB i l) (hB k l)))) (h.prop.near z hz)).trans
        (mul_le_mul_of_nonneg_right hΛ hX)
    · refine (pth_total_restrict S R _ partner hp (fun i _ j _ _ _ =>
        mul_nonneg (mul_nonneg (hw i j) (hB i j)) (Finset.sum_nonneg fun k _ => hT i k))).trans ?_
      exact (h.prop.partner z hz).trans (mul_le_mul_of_nonneg_right hΛ (sq_nonneg _))
    · exact (pth_prop_restrict S R rep (fun i j => mul_nonneg (hw i j)
        (Finset.sum_nonneg fun k _ => mul_nonneg (hT i k) (add_nonneg (hB i k) (hB j k))))
        (h.prop.repeated z hz)).trans (mul_le_mul_of_nonneg_right hΛ hB₀)
    · exact pth_prop_nonneg S R miss fun i j => mul_nonneg (hw i j) (add_nonneg (hH i) (hH j))
    · exact pth_prop_nonneg S R third fun i j => mul_nonneg (hw i j)
        (Finset.sum_nonneg fun k _ => mul_nonneg (hT i k) (hH k))

end ChaosF.Proofs
