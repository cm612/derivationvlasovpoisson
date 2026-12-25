module

public import ChaosF.Section9.Proofs.LngCTargetWitness
public import ChaosF.Section9.Proofs.LngCTargetLarge
public import ChaosF.Section9.Proofs.LngCTargetFirstLevel
public import ChaosF.Section9.Proofs.LngCTargetSpeeds
public import ChaosF.Section9.Proofs.LngCPushLevels
public import ChaosF.Section9.Proofs.LngBInhBox

/-! # Sampling and counting both visits on a long block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc eH)
open S9 Set Classical

def lngC_GridTubes {N : ℕ} (D : Block N) (H : Entries N) (t : ℝ) (Q : Pm) (m : ℕ) : Prop :=
  ∀ z ∈ Icc (1 / 100 : ℝ) (261 / 1000 + xD), ∀ l : ℕ, let U := 2 ^ l * (sc xr N / 4)
    U ≤ (N : ℝ) ^ (5 : ℝ) → lngC_Tubes Q m D H t z U

def lngC_Exceptions {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (t D' θ : ℝ) : Prop :=
  ∀ F : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (F x)) →
    ∃ X : Finset (Fin N), (X.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧
      ∀ i, i ∉ D.O → i ∉ X → crossP D H D.tf i ≤ D'/4 ∧ lngC_PriorOk P D H t F i

theorem lngC_target_block (P : Pm) (hκ : 0 < P.κ ∧ P.κ ≤ 1/1000000000)
    (hm : 7 ≤ P.m) (hc : 0 < P.C) (θ C : ℝ) (hθ : 0 < θ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N) (H : Entries N), Ready P D T pad Cf cf f → D.tf < pad → IsHistory D H →
      ∀ t ∈ Icc 0 D.tf, ∀ D' ∈ Icc (sc (eH - 1/1000) N) (sc xD N),
      ∀ Q : Pm, Q.Lv N = sc (P.κ/1000) N → ∀ m ≤ P.m, lngC_GridTubes D H t Q m →
      lngC_Regular D H C → lngC_Exceptions P D H t D' θ →
      ∀ Aux : Finset Pos, lngC_Centres D H t Aux →
      (∀ u ∈ Icc 0 D.tf, ∀ i, u ≤ entry D H i →
        ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 0 (D.γ 0 i)‖ ≤ sc xr N / 100) →
      ∃ (E : Finset (Fin N)) (F : ℝ → Finset VisitTest),
        (E.card : ℝ) ≤ 5 * θ * (D.k * (sc xD N / D')) ∧
        (∀ x, IsLvl N x → FinalList P D D' x (F x)) ∧
        ∀ i, i ∉ D.O → i ∉ E → D' ≤ imp D H t i → lngC_Witness P D H D' Aux F i := by
  obtain ⟨A,hA,hsp⟩ := lngC_target_speeds
  obtain ⟨B,hB,hlv⟩ := lngC_push_levels
  obtain ⟨C₁,_,N₁,h₁⟩ := lngC_target_first_level
  obtain ⟨C₂,_,N₂,h₂⟩ := lngC_target_level
  obtain ⟨N₃,h₃⟩ := lngC_target_large P hκ.1 (max C₁ C₂) (2*C+12) A B hA hB
  obtain ⟨N₄,h₄⟩ := lngC_push_cap P hκ.1 hc θ hθ
  obtain ⟨N₅,h₅⟩ := lngC_target_pairs P ⟨hκ.1,by linarith [hκ.2]⟩ (by omega) hc θ hθ
  obtain ⟨N₆,h₆⟩ := lngB_inh_box
  refine ⟨N₁+N₂+N₃+N₄+N₅+N₆,?_⟩
  intro N hn hN T pad Cf cf f D H hr hpad hh t ht D' hd Q hQ m hm' htub hreg he Aux hcent hfree
  have hp := lp_sc_pos (N := N) (by exact_mod_cast hN)
  have hd' := (hp _).trans_le hd.1
  have hbox := h₆ N (by omega) hN D P hr
  have hk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hr.k_low
  let K := D.k * (sc xD N / D')
  have hk' : D.k ≤ K := le_mul_of_one_le_right hk ((one_le_div hd').mpr hd.2)
  obtain ⟨S,hS,hs,hcover⟩ := hsp N hN
  obtain ⟨L,hL,hl⟩ := hlv N hN
  obtain ⟨hbig,hlog,hpow,hxr,htiny,hP,hg,hsize⟩ := h₃ N (by omega) hN
  obtain ⟨hsc,hlc,hsl⟩ := hsize S.card L.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) hS hl
  rw [← hQ] at hbig
  have hguard (i : Fin N) : S9.guard D i ≤ sc xr N / 4 := hg (Sec D i)
  have hv (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) (he' : u ≤ entry D H i) :=
    (hreg u ⟨hu.1,hu.2.trans ht.2⟩ i he').1.trans (hguard i)
  have hgrid (U : ℝ) (hu : U ∈ S) : sc xr N / 4 ≤ U ∧ U ≤ (N : ℝ) ^ (5 : ℝ) ∧
      ∀ z ∈ Icc (1 / 100 : ℝ) (261 / 1000 + xD), lngC_Tubes Q m D H t z U := by
    obtain ⟨⟨l,rfl⟩,hU⟩ := hs U hu
    exact ⟨le_mul_of_one_le_left (div_nonneg (hp _).le (by norm_num))
      (one_le_pow₀ (by norm_num)),hU,fun z hz => htub z hz l hU⟩
  have hlg (x : ℝ) (hx : x ≤ max C₁ C₂) : (x+1)*(logScale N+1) ≤ sc (P.κ/1000) N :=
    (mul_le_mul_of_nonneg_right (by linarith : x+1 ≤ max C₁ C₂+1)
      (by linarith [st_logScale_one hN])).trans hlog
  have hchoose := h₁ N (by omega) hN D H P Q m t (2*C+12) S hr.physical.beta hr.k_low
    hκ hm' hm hQ hbig (hlg C₁ (le_max_left _ _)) hpow hsc hxr hgrid hv htiny
  choose! J hJ hj hfirst using hchoose
  have hpick : lngC_FirstPick D H P t (2*C+12) S J := fun x hx => hfirst x hx.1
  have hlast := h₂ N (by omega) hN D H P Q m t D' (2*C+12) S hr.physical.beta hr.k_low
    hd' hd.2 hκ hm' hm hQ hbig (hlg C₂ (le_max_right _ _)) hpow hsc hxr hgrid hv
  obtain ⟨E,F,hE,hF,hfinal⟩ := lngC_target_last hN hκ.1 hr.physical.range.1 hL hlc hlast
    hr.lists.one K rfl (hk.trans hk') (fun l M => h₄ N (by omega) hN K l M (hr.k_low.trans hk'))
  obtain ⟨W,hW,hw⟩ := h₅ N (by omega) hN D H hr.physical.beta hr.k_low hr.k_up D' hd L hlc hL
    F J hF (fun x hx => ⟨hJ x hx.1,hj x hx.1⟩) hr.lists.two
  obtain ⟨X,hX,hx⟩ := he F (fun x h => (hF x h).1)
  refine ⟨E ∪ W ∪ X,F,?_,fun x h => (hF x h).1,?_⟩
  · have h : ((E ∪ W ∪ X).card : ℝ) ≤ E.card + (W.card : ℝ) + X.card := by
      exact_mod_cast (Finset.card_union_le _ X).trans (Nat.add_le_add_right (Finset.card_union_le E W) _)
    dsimp only [K] at hE
    linarith
  intro i hi hi' h
  simp only [Finset.mem_union,not_or] at hi'
  obtain ⟨hcross,hprior⟩ := hx i hi hi'.2
  exact lngC_target_witness hN hr hP hpad hh hi hC ht hd' hL hreg S hcover hbox
    (hguard i) hsl hcross h J F hpick (hfinal i hi hi'.1.1) (hw i hi hi'.1.2)
    hprior hcent (fun u hu => hfree u hu i)

end ChaosF.Proofs
