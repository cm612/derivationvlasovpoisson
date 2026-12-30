module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAForestProb
public import ChaosF.Section9.Proofs.LngAForestMass
public import ChaosF.Section9.Proofs.LngCForestDet
public import ChaosF.Section9.Proofs.LngAVelGrid
public import ChaosF.Section9.Proofs.LngAVisitOne

/-! # The rooted forest estimate for long intervals (L10994–11030) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set Classical
open RepulsiveChaos (productLaw)

lemma lngA_fsize {N n : ℕ} {P : Pm} {D : Block N} {L : Finset (VisitTest × ℝ)}
    {S R : Finset (Fin N)} {Aux : Finset Pos} {T : Fin n → Finset (Fin N)}
    (hB : IsBuilt P D L S R Aux T) :
    S.card ≤ R.card + n * P.m₀ ∧ n ≤ S.card := by
  constructor
  · calc S.card = (R ∪ Finset.univ.biUnion T).card := by rw [hB.union]
      _ ≤ R.card + (Finset.univ.biUnion T).card := Finset.card_union_le _ _
      _ ≤ R.card + ∑ i, (T i).card := by gcongr; exact Finset.card_biUnion_le
      _ ≤ R.card + n * P.m₀ := by
          gcongr
          calc ∑ i, (T i).card ≤ ∑ _i : Fin n, P.m₀ := Finset.sum_le_sum (fun i _ => (hB.tree i).2.1)
            _ = n * P.m₀ := by simp
  · have hb : (Finset.univ.biUnion T).card = ∑ i, (T i).card :=
      Finset.card_biUnion (fun i _ j _ hij => hB.disjoint.2 i j hij)
    have hpos : n ≤ ∑ i, (T i).card := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i, (T i).card := Finset.sum_le_sum (fun i _ => Finset.card_pos.2 (hB.tree i).1)
    have hsub : Finset.univ.biUnion T ⊆ R ∪ Finset.univ.biUnion T := Finset.subset_union_right
    rw [hB.union]
    calc n ≤ (Finset.univ.biUnion T).card := by rw [hb]; exact hpos
      _ ≤ (R ∪ Finset.univ.biUnion T).card := Finset.card_le_card hsub

lemma lngA_fvelocity_card (N m : ℕ) (hN : 2 ≤ N) :
    (vc_vgrid (vc_eps N m) (vc_nn N m)).card ≤ (2*N)^(14*(10*m + 20)+35) := by
  let b := 2 * vc_nn N m + 2
  let M := (2 * N) ^ (40 * m + 62)
  have hB : b ^ 10 ≤ M := by
    have h := ol_numeric N m hN
    rw [← vc_nn_eq N m hN] at h
    unfold b M
    omega
  have hb : 0 < b := by unfold b; omega
  have hV : (vc_vgrid (vc_eps N m) (vc_nn N m)).card ≤ M := by
    refine (vc_vgrid_card _ _).trans ((Nat.pow_le_pow_left (show 2 * vc_nn N m + 1 ≤ b
      from Nat.le_succ _) 3).trans ((Nat.pow_le_pow_right hb (by decide : 3 ≤ 10)).trans hB))
  exact hV.trans (Nat.pow_le_pow_right (by omega : 0 < 2*N) (by omega))

theorem lngA_list_forest (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ CR : ℝ, 1 ≤ CR → ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → P.γ = γ → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.k = k → D.γ 0 = Z → ForestOK P D := by
  obtain ⟨γ,hγ,N₁,h₁⟩ := lngA_forest_prob (α := VisitTest × ℝ) (10*m+20) m₀ κ a hκ ha
  refine ⟨γ,hγ,?_⟩
  intro CR _
  by_cases hpad : 0 < pad
  case neg => exact ⟨0,fun _ _ _ _ _ _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨N₂,h₂⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨N₃,h₃⟩ := lngA_fmass T pad Cf cf κ hκ m₀
  refine ⟨N₁+N₂+N₃,?_⟩
  intro P hPm₀ hPm hPk hPγ f hf φ hφ N hN₀ hN t₀ ht k hk _
  obtain ⟨_,_,hH1,hHpad,hHg⟩ := h₂ N (by omega) hN
  let K := (N : ℝ) ^ (κ/20)
  have hK : 1 ≤ K := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hPk]
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν,hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  letI : IsProbabilityMeasure ν := hν
  let Γ := lngA_fgrid φ t₀ N m
  let V := vc_vgrid (vc_eps N m) (vc_nn N m)
  let ok (σ : Finset (VisitTest × ℝ)) := (∀ e ∈ σ, 0 < e.2) ∧
    (N : ℝ) * (∑ e ∈ σ, cost e.1 * e.2 ^ 3) ≤ 128 * (N : ℝ)^(-(2*κ))
  let E (σ : Finset (VisitTest × ℝ)) := lngA_ftree m₀ N (lngA_froot ν φ t₀ (K+1) σ)
  have hΓ : Γ.card ≤ (2*N)^(14*(10*m+20)+35) :=
    (Nat.le_succ _).trans ((lngA_fgrid_card φ t₀ N m hN).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*N) (by omega)))
  obtain ⟨G,hG,hexc⟩ := h₁ N (by omega) hN k hk ν Γ V ok E
    (fun σ => lngA_ftree_meas _ _ _ (lngA_froot_meas _ _ _ _ _)) hΓ (lngA_fvelocity_card N m hN)
    (fun σ hσ hs => h₃ f hf φ hφ t₀ ht N m (by omega) hN σ hσ hs.1 hs.2)
  refine ⟨G,by rw [hprod N]; exact hG,?_⟩
  intro Z hZ D hDφ hDt hDk hDZ lists hL S R Aux n T' hB hS1 hS2
  by_contra! hroots
  obtain ⟨σ,hσ,hσc,hσp,hσm,W,hW,hWc,hev⟩ := lngC_fdet hN P D hf (by rwa [hDφ])
    (by rwa [hDt]) hH1 hHpad hHg (by rwa [hPK]) K hPK.le ν lists hL S R Aux T' hB
  obtain ⟨hlo,hhi⟩ := lngA_fsize hB
  rw [hPm₀] at hlo
  rw [hPγ,hDk] at hroots
  rw [hDk] at hS1 hS2
  rw [hDφ,hDt,hPm] at hσ
  rw [hPk,hDk] at hσc
  rw [hPk] at hσm
  rw [hPm] at hW
  rw [hPm₀,hDφ,hDt,hDZ] at hev
  have hw : (W.card : ℝ) ≤ Aux.card := by exact_mod_cast hWc
  have hs : (S.card : ℝ) ≤ R.card + (n : ℝ) * m₀ := by exact_mod_cast hlo
  exact hexc Z hZ σ hσ ⟨hσp,hσm⟩ hσc W hW (by linarith [Nat.cast_nonneg (α := ℝ) R.card])
    R.card n (by linarith [Nat.cast_nonneg (α := ℝ) Aux.card])
    ((Nat.cast_le.mpr hhi).trans hS2) (by linarith [Nat.cast_nonneg (α := ℝ) Aux.card]) hev

end ChaosF.Proofs
