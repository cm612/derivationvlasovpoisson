module

public import ChaosF.Section9.Proofs.LngCTargetWitness
public import ChaosF.Section9.Proofs.LngCTargetLarge
public import ChaosF.Section9.Proofs.LngCLateLevel
public import ChaosF.Section9.Proofs.LngCLateTubes
public import ChaosF.Section9.Proofs.LngCLatePrior
public import ChaosF.Section9.Proofs.LngCTargetFirstShell
public import ChaosF.Section9.Proofs.LngCTargetSpeeds
public import ChaosF.Section9.Proofs.LngCPushLevels
public import ChaosF.Section9.Proofs.LngBInhBox

/-! # A fast predecessor must visit the dagger catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc eH)
open S9 Set Classical


def lngC_LateFast {N : ℕ} (D : Block N) (H : Entries N) (t : ℝ) (i : Fin N) : Prop :=
  lngC_LateReached D H t i ∧ (∀ k, ¬ lngC_LatePrior D H i k) ∧
    (∀ u ∈ Ico 0 (att D H (sc xDd N) i), ∀ l ∈ cur D H u,
        D.r u i l ≤ sc xb N → sc xVd N ≤ D.w u i l) ∧
    partI D H (fun _ => D.tf+1) (sc xVd N / logScale N) (att D H (sc xDd N) i) i ≤ sc xDd N / 4

theorem lngC_late_block (P : Pm) (hκ : 0 < P.κ ∧ P.κ ≤ 1/1000000000)
    (hm : 7 ≤ P.m) (C : ℝ) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N) (H : Entries N), Ready P D T pad Cf cf f → D.tf < pad → IsHistory D H →
      ∀ t ∈ Icc 0 D.tf, ∀ Q : Pm, Q.Lv N = sc (P.κ/1000) N →
      ∀ m ≤ P.m, lngC_LateGrid D H t Q m → lngC_Regular D H C →
      ∃ L : Finset VisitTest, (L.card : ℝ) ≤ sc (-(3 * P.κ)) N * D.k ∧
        (∀ τ ∈ L, LOk P D τ ∧ τ.mean ≤ sc (75 / 1000 - 1) N) ∧
        ∀ i, lngC_LateFast D H t i → ∃ τ ∈ L, ∃ u, Hits P D τ u i := by
  obtain ⟨A,hA,hsp⟩ := lngC_target_speeds
  obtain ⟨B,hB,hlv⟩ := lngC_push_levels
  obtain ⟨C₁,_,N₁,h₁⟩ := lngC_late_level
  obtain ⟨N₃,h₃⟩ := lngC_target_large P hκ.1 C₁ C A B hA hB
  obtain ⟨N₆,h₆⟩ := lngB_inh_box
  refine ⟨N₁+N₃+N₆,?_⟩
  intro N hn hN T pad Cf cf f D H hr hpad hh t ht Q hQ m hm' htub hreg
  have hp := lp_sc_pos (N := N) (by exact_mod_cast hN)
  have hbox := h₆ N (by omega) hN D P hr
  obtain ⟨S,hS,hs,hcover⟩ := hsp N hN
  obtain ⟨L,hL,hl⟩ := hlv N hN
  obtain ⟨hbig,hlog,hpow,hxr,htiny,hP,hg,hsize⟩ := h₃ N (by omega) hN
  obtain ⟨hsc,hlc,hsl⟩ := hsize S.card L.card (Nat.cast_nonneg _) (Nat.cast_nonneg _) hS hl
  rw [← hQ] at hbig
  have hguard (i : Fin N) : S9.guard D i ≤ sc xr N / 4 := hg (Sec D i)
  have hv (i : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) (he' : u ≤ entry D H i) :=
    (hreg u ⟨hu.1,hu.2.trans ht.2⟩ i he').1.trans (hguard i)
  have hgrid (U : ℝ) (hu : U ∈ S) : sc xr N / 4 ≤ U ∧ U ≤ (N : ℝ) ^ (5 : ℝ) ∧
      ∀ z ∈ Icc (1 / 1000 : ℝ) (261 / 1000 + xD), lngC_Tubes Q m D H t z U := by
    obtain ⟨⟨l,rfl⟩,hU⟩ := hs U hu
    exact ⟨le_mul_of_one_le_left (div_nonneg (hp _).le (by norm_num))
      (one_le_pow₀ (by norm_num)),hU,fun z hz => htub z hz l hU⟩
  obtain ⟨J,hJ,hj,hfirst⟩ := h₁ N (by omega) hN D H P Q m t C S hr.physical.beta hr.k_low
    hκ hm' hm hQ hbig hlog hpow hsc hxr hgrid hv
  refine ⟨J,hJ,hj,?_⟩
  rintro i ⟨⟨ho,hsec,v,hv',hev,hav⟩,hprior,hslow,hpart⟩
  let a := att D H (sc xDd N) i
  obtain ⟨ha,heq⟩ := lngC_target_prior hN hr.physical hh
    (show v ∈ Icc 0 D.tf from ⟨hv'.1,hv'.2.trans ht.2⟩) hev hav
  have hat : a ∈ Icc 0 t := ⟨ha.1,hav.le.trans hv'.2⟩
  have hae : a ≤ entry D H i := hav.le.trans hev
  have had : a ∈ Icc 0 D.tf := ⟨hat.1,hat.2.trans ht.2⟩
  let X := sc xVd N / logScale N
  have hreg' : ∀ u ∈ Ico 0 a, ∀ j, j ≠ i → j ∉ cur D H u → D.r u i j ≤ sc xb N → X ≤ D.w u i j := by
    intro u hu j hji hj hr'
    have hfast : 2 * sc xVd N < D.w u i j := lt_of_not_ge fun h =>
      hprior j ⟨hji,u,hu,hj,hr',h⟩
    have hX : X ≤ sc xVd N := div_le_self (hp _).le (st_logScale_one hN)
    linarith only [hfast,hX,hp xVd]
  let A' := sc xDd N / sc (P.κ/1000) N
  have hA' : 0 < A' := div_pos (hp _) (hp _)
  have hsmall : (S.card : ℝ) * A' ≤ sc xDd N / 4 := by
    have hs' : 4 * (S.card:ℝ) ≤ sc (P.κ/1000) N :=
      (le_mul_of_one_le_right (by positivity) (by simp)).trans hsl
    unfold A'
    rw [← mul_div_assoc, div_le_div_iff₀ (hp _) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left hs' (hp xDd).le]
  have hsum : partI D H (fun _ => D.tf+1) X a i + S.card*A' < tot D H a i := by
    unfold a X
    rw [heq]
    linarith only [hpart,hsmall,hp xDd]
  obtain ⟨U,hU,hU',hgt⟩ := lngC_target_first_shell hN hr.physical hr.data.pad_pos
    (by linarith [hr.physical.start.2]) hh i had hae S hcover hbox
    (fun u hu => hv i u ⟨hu.1,hu.2.trans hat.2⟩ (hu.2.trans hae)) hA'.le
    (dps_sc_mono (by omega) (show xr ≤ xVd by norm_num [xr,xVd,eta]))
    (fun u hu l hl h => hslow u hu l hl ((show D.r u i l = D.r u l i from norm_sub_rev _ _).trans_le h))
    hreg' hsum
  have hpt : lngC_Portion D H (min t a) C A' U xDd 0 i := by
    rw [min_eq_right hat.2]
    refine ⟨ho,0,⟨le_rfl,hat.1⟩,a,⟨hat.1,le_rfl⟩,hae,le_rfl,hgt,?_⟩
    intro u hu
    exact (hreg u ⟨hu.1,hu.2.trans had.2⟩ i (hu.2.trans hae)).2.2 hsec xDd
      (by norm_num [mem_Icc,xe,xDd,xD,eta]) hu.2
  obtain ⟨τ,hτ,u,_,h⟩ := hfirst U hU hU' i hpt
  exact ⟨τ,hτ,u,h⟩

end ChaosF.Proofs
