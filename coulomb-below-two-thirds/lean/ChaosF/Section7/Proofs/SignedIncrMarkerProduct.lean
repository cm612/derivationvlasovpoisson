module
public import ChaosF.Section7.Proofs.SignedIncrActualMarkerError

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- The frozen launch-translation approximation of the marker. -/
noncomputable def signedIncrAffineMarker {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (Em : ℝ → ℝ) (i k : Fin N) : ℝ :=
  PartF.Level1.markerW Em (fun t => (F.rel s Zh i k t).1+scRf N • (ξ k-ξ i))
    (scRf N) F.P.ωm F.P.ψm F.α F.θ

/-- Only the two coarse connected components pay the marker
replacement cost. The bound is independent of the array size. -/
theorem signed_incr_marker_product_error {F : Pred} {N : ℕ}
    (s : ℝ) (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖  ≤  1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0<scRf N) (hexp : Real.exp (max 1 Cf*scTau N)  ≤  2)
    (Em : ℝ → ℝ) (hEm : ∀ t, Em t ∈ Icc (0:ℝ) 1)
    (H : ℝ) (hH : 0 ≤ H) (hwindow : ∀ t ∈ Icc F.α F.θ,Em t≠0 → |t-s| ≤ H)
    (L : ℝ≥0) (hLip : LipschitzWith L F.P.ωm) (A Λ : ℝ) (hA : 8 ≤ A)
    (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S) (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) :
    |F.mark s (shift Zh ξ) Em i j-
      (∏ k ∈ (Finset.univ.erase i).erase j,
        (1-signedIncrAffineMarker (F:=F) s Zh ξ Em i k)*
        (1-signedIncrAffineMarker (F:=F) s Zh ξ Em j k))|  ≤  4*Λ*((L:ℝ)*(4*Cf*H^2)) := by
  classical
  let Z := shift Zh ξ
  let D := (L:ℝ)*(4*Cf*H^2)
  let U := (Finset.univ.erase i).erase j
  let J := F.ccomp s Zh A i ∪ F.ccomp s Zh A j
  let W := U ∩ J
  let f := fun k => (1-F.mw s Z Em i k)*(1-F.mw s Z Em j k)
  let g := fun k => (1-signedIncrAffineMarker (F:=F) s Zh ξ Em i k)*
    (1-signedIncrAffineMarker (F:=F) s Zh ξ Em j k)
  have hCf := h.env.data.C_pos.le
  have hD : 0 ≤ D := by unfold D; positivity
  have h₁ (l k : Fin N) : F.mw s Z Em l k  ∈  Icc (0:ℝ) 1 :=
    pi_markerW_bounds Em hEm F.P.ωm hP.ωm.2.1 F.P.ψm hP.ψm.nonneg hP.ψm.one _ _ _ _
  have h₂ (l k : Fin N) : signedIncrAffineMarker (F:=F) s Zh ξ Em l k ∈ Icc (0:ℝ) 1 :=
    pi_markerW_bounds Em hEm F.P.ωm hP.ωm.2.1 F.P.ψm hP.ψm.nonneg hP.ψm.one _ _ _ _
  have hunit (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
      (1-u)*(1-v) ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2),
      mul_le_one₀ (by linarith [hu.1]) (sub_nonneg.mpr hv.2) (by linarith [hv.1])⟩
  have hf (k : Fin N) : f k ∈ Icc (0:ℝ) 1 := hunit _ _ (h₁ i k) (h₁ j k)
  have hg (k : Fin N) : g k ∈ Icc (0:ℝ) 1 := hunit _ _ (h₂ i k) (h₂ j k)
  have hdiff (l k : Fin N) :
      |F.mw s Z Em l k-signedIncrAffineMarker (F:=F) s Zh ξ Em l k| ≤ D :=
    signed_incr_actual_marker_error s Zh ξ hξ P Bs T pad Cf cf h hP hR hexp Em hEm H hH hwindow L hLip l k
  have hpair (k : Fin N) : |f k-g k| ≤ 2*D := by
    let a := F.mw s Z Em i k
    let b := F.mw s Z Em j k
    let c := signedIncrAffineMarker (F:=F) s Zh ξ Em i k
    let d := signedIncrAffineMarker (F:=F) s Zh ξ Em j k
    change |(1-a)*(1-b)-(1-c)*(1-d)|  ≤  _
    rw [show (1-a)*(1-b)-(1-c)*(1-d)=(1-a)*(d-b)+(c-a)*(1-d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (h₁ i k).2),
      abs_of_nonneg (sub_nonneg.mpr (h₂ j k).2),abs_sub_comm d b,abs_sub_comm c a]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by linarith [(h₁ i k).1])).trans (hdiff j k))
      ((mul_le_of_le_one_right (abs_nonneg _) (by linarith [(h₂ j k).1])).trans (hdiff i k))).trans_eq (by ring)
  have hzero (l k : Fin N) (hlk : l≠k) (hn : k∉F.ccomp s Zh A l) :
      F.mw s Z Em l k=0 ∧ signedIncrAffineMarker (F:=F) s Zh ξ Em l k=0 := by
    have hna : ¬(F.cgraph s Zh A).Adj l k := by
      intro hadj
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩)
    constructor
    · exact signed_incr_marker_nonadj s Zh P Bs T pad Cf cf h hP (scRf N) A rfl hR hA l k hlk hna Em
        (fun t => (F.rel s Z l k t).1) (fun t ht => (norm_fst_le _).trans
          (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ l k t ht))
    · apply signed_incr_marker_nonadj s Zh P Bs T pad Cf cf h hP (scRf N) A rfl hR hA l k hlk hna Em
      intro t _
      change ‖(F.rel s Zh l k t).1+scRf N • (ξ k-ξ l)-(F.rel s Zh l k t).1‖ ≤ _
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
      exact ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hξ k) (hξ l))) hR.le)).trans
        (by linarith [hR.le])
  have hz (k : Fin N) (hk : k ∈ U) (hkn : k∉W) : |f k-g k|=0 := by
    have hJ : k∉J := fun hJ => hkn (Finset.mem_inter.mpr ⟨hk,hJ⟩)
    have hki : k≠i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj : k≠j := (Finset.mem_erase.mp hk).1
    have hh₁ := hzero i k hki.symm (fun hki => hJ (Finset.mem_union.mpr (Or.inl hki)))
    have hh₂ := hzero j k hkj.symm (fun hkj => hJ (Finset.mem_union.mpr (Or.inr hkj)))
    simp [f,g,hh₁.1,hh₂.1,hh₁.2,hh₂.2]
  have hW : (W.card:ℝ) ≤ 2*Λ := by
    have h₁ : (W.card:ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h₂ : (J.card:ℝ) ≤ (F.ccomp s Zh A i).card+(F.ccomp s Zh A j).card := by
      exact_mod_cast Finset.card_union_le _ _
    exact h₁.trans (h₂.trans (by linarith [hS.comp i hi,hS.comp j hj]))
  change |(∏ k ∈ U,f k)-(∏ k ∈ U,g k)| ≤ _
  refine (restore_prod_diff U f g (fun k _ => hf k) (fun k _ => hg k)).trans ?_
  rw [←Finset.sum_subset (Finset.inter_subset_left : W⊆U) (fun k hk hkn => hz k hk hkn)]
  calc
    _  ≤  ∑ _  ∈  W,2*D := Finset.sum_le_sum (fun k _ => hpair k)
    _ = (W.card:ℝ)*(2*D) := by simp [nsmul_eq_mul]
    _  ≤  _ := (mul_le_mul_of_nonneg_right hW (by positivity)).trans_eq (by unfold D; ring)

end ChaosF.S7
