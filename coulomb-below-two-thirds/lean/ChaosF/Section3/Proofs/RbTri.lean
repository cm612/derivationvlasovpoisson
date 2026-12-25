module

public import ChaosF.Section3.Proofs.RbTriA

/-! # Part F, Section 3: the trichotomy for the primary labels of `reach_bound` (prefix `rch_`)

`rch_tri`: for a level `g ≥ c` and a primary label `j` with `D_g ≤ 𝒜_j(t)`, outside the bad groups
`Bd` (counted by weights, using `rch_mixed_stop`, `rta_slow_full` and `rch_count`), the group of `j`
either receives impulse at a dyadic speed `U_{c,2}(g)`-shell before its crossing time `𝒜 = D_g`
(alternative (A)), or at a dyadic speed of `U_{c,1}` before the crossing of `D_c` or an impulse of
speed `≤ U_{c,1}(g)` before `cr_c` (alternative (B) or (C)).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

set_option maxHeartbeats 790000 in
/-- **The trichotomy** (`rch_tri`): for a primary label `j` in reach at the level `g`, outside the bad
groups `Bd`, either the impulse at a dyadic speed of `U_{c,2}(g)` is received before the crossing time
of `D_g` (alternative (A)), or the impulse of `j₁` at speeds `≤ U_{c,1}` or `> U_{c,1}` precedes the
crossing time of `D_c` (alternatives (B), (C)). -/
theorem rch_tri (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ g : ℝ, IsLevel N g → cStar ≤ g →
      ∃ Bd : Finset (Finset (Fin N)), (Bd.card : ℝ) * sc (eD g) N ≤
          C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N ∧
        ∀ j, D.kind j = .primary → sc (eD g) N ≤ H.Amax D t j → D.grp j ∉ Bd →
          ((∃ j₂ ∈ D.grp j, rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N ≤
                rch_cr D H t (sc (eD g) N) j ∧ rch_cr D H t (sc (eD g) N) j ≤ t ∧
              rch_cr D H t (sc (eD g) N) j ≤ H.entry D j₂ ∧
              ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5 ∧
                sc (eD g) N / (C₁ * logScale N) ≤
                  H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2))
                    (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - g) * eP) N)
                    (rch_cr D H t (sc (eD g) N) j) j₂)) ∧
          ((∃ j₁ ∈ D.grp j, ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧
              (2 : ℝ) ^ l * (Uc N true g / 2) ≤ (N : ℝ) ^ 5 ∧
              sc (eD cStar) N / (C₁ * logScale N) ≤
                H.shellImpulse D ((2 : ℝ) ^ l * (Uc N true g / 2)) 0
                  (rch_cr D H t (sc (eD cStar) N) j) j₁) ∨
           (∃ j₁ ∈ D.grp j, ∃ u ∈ Ico 0 (rch_cr D H t (sc (eD cStar) N) j), u ≤ H.entry D j₁ ∧
              ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true g)) := by
  obtain ⟨C1d, hC1d, Nd, hdy⟩ := rch_dyadic ζ hζ T pad Cf cf m₀ m₁ hpadpos K CR hK hCR
  obtain ⟨Cs, hCs, ms, Ns, hs⟩ := rch_mixed_stop ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  obtain ⟨Csl, hCsl, msl, Nsl, hsl⟩ := rta_slow_full ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  obtain ⟨Npad, hPad⟩ := mk_pad pad hpadpos
  refine ⟨3 * C1d, by linarith, 3 * ((m₀ : ℝ) + 1) * (Cs + Csl),
    mul_pos (by positivity) (by linarith), max ms msl, max (max Ns Nsl) (max Nd Npad), ?_⟩
  intro f N hN hN2 D hζD hR H hH n t hP g hgL hg
  have hNs : Ns ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNsl : Nsl ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNd : Nd ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNp : Npad ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hD := hR.physical
  have hcur := hP.1
  have ht : 0 ≤ t := hcur.2.1
  have htf : t ≤ D.tf := hcur.2.2.1
  have hO0 : 0 ≤ D.tf := le_trans ht htf
  have hrange := hH.range
  have hpad : D.tf < pad := lt_of_le_of_lt hD.range.2 (hPad N hNp hN2)
  have hkpos : 0 ≤ D.k :=
    le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _) hR.k_low
  have hN2R : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hLS : logScale N = Real.log (2 * N) := rfl
  have hLge : 1 ≤ logScale N := by
    have h4 : Real.exp 1 ≤ 2 * N := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h4
    rw [Real.log_exp] at this
    rw [hLS]; exact this
  have hL0 : 0 ≤ logScale N := by linarith
  have heP : 0 ≤ eP := by unfold eP eta; norm_num
  have hc0 : 0 ≤ cStar := by unfold cStar; norm_num
  have hg0 : 0 ≤ g := le_trans hc0 hg
  set xc := sc (eD cStar) N with hxc
  set xg := sc (eD g) N with hxg
  set Dp := sc (eH + (cStar - g) * eP) N with hDp
  have hxc0 : 0 < xc := rch_sc_pos N hN2 _
  have hxg0 : 0 < xg := rch_sc_pos N hN2 _
  have hDp0 : 0 < Dp := rch_sc_pos N hN2 _
  have hxcg : xc ≤ xg := rch_sc_mono N (by omega) (by unfold eD; linarith [mul_le_mul_of_nonneg_right hg heP])
  have hLpow : ∀ a : ℕ, a ≤ max ms msl → logScale N ^ a ≤ logScale N ^ max ms msl :=
    fun a ha => pow_le_pow_right₀ hLge ha
  -- the stops and the weights
  obtain ⟨s, hsdef⟩ : ∃ s : Fin N → ℝ, ∀ k, s k = min t (min (rch_cr D H t xg k) (rch_cr D H t xc k + Dp)) :=
    ⟨_, fun k => rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin N → ℝ, ∀ k, σ k = min (H.entry D k) (min t (rch_cr D H t xg k)) :=
    ⟨_, fun k => rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : Fin N → ℝ, ∀ k, w k = if D.kind k = .primary then H.A D (s k) k else 0 :=
    ⟨_, fun k => rfl⟩
  obtain ⟨sw, hswdef⟩ : ∃ sw : Fin N → ℝ, ∀ k, sw k = if D.kind k = .primary then
      ∫ u in (0 : ℝ)..(σ k), ∑ i ∈ (H.cur D u).filter (fun i => D.r u i k ≤ D.bj k ∧
        ‖(D.γ u i).2 - (D.bar u k).2‖ ≤ Uc N false g), D.F u i k else 0 := ⟨_, fun k => rfl⟩
  have hs0 : ∀ k, 0 ≤ s k := fun k => by
    rw [hsdef]
    exact le_min ht (le_min (rch_cr_nonneg D H t xg ht k) (by linarith [rch_cr_nonneg D H t xc ht k]))
  have hσ0 : ∀ k, 0 ≤ σ k ∧ σ k ≤ H.entry D k ∧ σ k ≤ t := fun k => by
    rw [hσdef]
    exact ⟨le_min (entry_nonneg D hO0 H hrange k) (le_min ht (rch_cr_nonneg D H t xg ht k)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hstop0 : ∀ k, 0 ≤ min (s k) (H.entry D k) ∧ min (s k) (H.entry D k) ≤ H.entry D k ∧
      min (s k) (H.entry D k) ≤ t := fun k =>
    ⟨le_min (hs0 k) (entry_nonneg D hO0 H hrange k), min_le_right _ _,
      (min_le_left _ _).trans (by rw [hsdef]; exact min_le_left _ _)⟩
  have hsA : ∀ k, D.kind k = .primary → ∀ u ∈ Icc 0 (min (s k) (H.entry D k)),
      u ≤ rch_cr D H t xc k ∨ (u ≤ rch_cr D H t xc k + Dp ∧ H.Amax D u k ≤ xg) := by
    intro k _ u hu
    have hus : u ≤ s k := hu.2.trans (min_le_left _ _)
    rw [hsdef] at hus
    by_cases hle : u ≤ rch_cr D H t xc k
    · exact Or.inl hle
    · right
      have h1 : u ≤ rch_cr D H t xg k := (hus.trans (min_le_right _ _)).trans (min_le_left _ _)
      have h2 : u ≤ rch_cr D H t xc k + Dp := (hus.trans (min_le_right _ _)).trans (min_le_right _ _)
      have h3 : u ≤ t := hus.trans (min_le_left _ _)
      refine ⟨h2, rta_amax_le D hD hN2 H hrange t xg ht htf hxg0.le k
        (⟨hu.1, le_min h3 h1⟩ : u ∈ Icc 0 (min t (rch_cr D H t xg k)))⟩
  have hσA : ∀ k, D.kind k = .primary → ∀ u ∈ Icc 0 (min t (σ k)), H.Amax D u k ≤ xg := by
    intro k _ u hu
    have hσu : u ≤ rch_cr D H t xg k := by
      have h1 := hu.2.trans (min_le_right _ _)
      rw [hσdef] at h1
      exact (h1.trans (min_le_right _ _)).trans (min_le_right _ _)
    exact rta_amax_le D hD hN2 H hrange t xg ht htf hxg0.le k
      (⟨hu.1, le_min (hu.2.trans (min_le_left _ _)) hσu⟩ : u ∈ Icc 0 (min t (rch_cr D H t xg k)))
  have hw0 : ∀ k, 0 ≤ w k := fun k => by
    rw [hwdef k]
    split_ifs
    · exact rh_A_nonneg D hD H hH (hs0 k) k
    · exact le_rfl
  have hsw0 : ∀ k, 0 ≤ sw k := fun k => by
    rw [hswdef k]
    split_ifs
    · exact intervalIntegral.integral_nonneg (hσ0 k).1 (fun u _ => Finset.sum_nonneg fun i _ => rg_F_nonneg D u i k)
    · exact le_rfl
  -- the two sums of the weights
  have hstopsum := hs f N hNs hN2 D hζD hR H hH n t hP g hgL hg (fun k => min (s k) (H.entry D k))
    hstop0 (fun k hk u hu => hsA k hk u hu)
  have hslsum := hsl f N hNsl hN2 D hζD hR H hH n t hP g hgL hg σ hσ0 hσA
  have hwsum : ∑ k, w k = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary),
      H.A D (min (s j) (H.entry D j)) j := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [hwdef k, rch_A_min]
  have hswsum : ∑ k, sw k = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .primary),
      ∫ u in (0 : ℝ)..(σ j), ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j ≤ D.bj j ∧
        ‖(D.γ u i).2 - (D.bar u j).2‖ ≤ Uc N false g), D.F u i j := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun k _ => hswdef k)
  -- the bad groups
  obtain ⟨P1, hP1⟩ : ∃ P : Finset (Fin N), ∀ k, k ∈ P ↔
      (D.kind k = .primary ∧ xg ≤ H.Amax D t k ∧ xg / 3 ≤ w k) :=
    ⟨Finset.univ.filter (fun k => D.kind k = .primary ∧ xg ≤ H.Amax D t k ∧ xg / 3 ≤ w k),
      fun k => by simp⟩
  obtain ⟨P2, hP2⟩ : ∃ P : Finset (Fin N), ∀ k, k ∈ P ↔
      (D.kind k = .primary ∧ xg ≤ H.Amax D t k ∧ xg / 3 ≤ sw k) :=
    ⟨Finset.univ.filter (fun k => D.kind k = .primary ∧ xg ≤ H.Amax D t k ∧ xg / 3 ≤ sw k),
      fun k => by simp⟩
  have hP1O : ∀ a ∈ P1, a ∉ D.O := by
    intro a ha hO
    obtain ⟨hk, -, hwa⟩ := (hP1 a).1 ha
    rw [hwdef a, if_pos hk, rg_A_omit D H (hs0 a) hO] at hwa
    linarith
  have hP2O : ∀ a ∈ P2, a ∉ D.O := by
    intro a ha hO
    obtain ⟨hk, -, hwa⟩ := (hP2 a).1 ha
    rw [hswdef a, if_pos hk] at hwa
    have hz : min 0 (min t (rch_cr D H t xg a)) = 0 :=
      min_eq_left (le_min ht (rch_cr_nonneg D H t xg ht a))
    have hσa : σ a = 0 := by rw [hσdef a, rta_entry_O D H hO, hz]
    rw [hσa, intervalIntegral.integral_same] at hwa
    linarith
  have hsz : ∀ k, k ∉ D.O → (D.grp k).card ≤ m₀ := fun k hk => hR.ref.size k hk
  have hc1 := rta_count D m₀ P1 w hw0 (xg / 3) (by positivity)
    (fun a ha => ((hP1 a).1 ha).2.2) hP1O hsz
  have hc2 := rta_count D m₀ P2 sw hsw0 (xg / 3) (by positivity)
    (fun a ha => ((hP2 a).1 ha).2.2) hP2O hsz
  refine ⟨P1.image D.grp ∪ P2.image D.grp, ?_, ?_⟩
  · have hU : ((P1.image D.grp ∪ P2.image D.grp).card : ℝ) ≤
        ((P1.image D.grp).card : ℝ) + ((P2.image D.grp).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have hSw1 : ∑ k, w k ≤ Cs * logScale N ^ ms * D.k * sc (ed0 + 2 * cStar * eP) N := by
      rw [hwsum]; exact hstopsum
    have hSw2 : ∑ k, sw k ≤ Csl * logScale N ^ msl * D.k * sc (ed0 + 2 * cStar * eP) N := by
      rw [hswsum]; exact hslsum
    have hX0 : 0 ≤ sc (ed0 + 2 * cStar * eP) N := (rch_sc_pos N hN2 _).le
    have hM1 : Cs * logScale N ^ ms * D.k * sc (ed0 + 2 * cStar * eP) N ≤
        Cs * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N := by
      apply mul_le_mul_of_nonneg_right _ hX0
      apply mul_le_mul_of_nonneg_right _ hkpos
      exact mul_le_mul_of_nonneg_left (hLpow ms (le_max_left _ _)) hCs.le
    have hM2 : Csl * logScale N ^ msl * D.k * sc (ed0 + 2 * cStar * eP) N ≤
        Csl * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N := by
      apply mul_le_mul_of_nonneg_right _ hX0
      apply mul_le_mul_of_nonneg_right _ hkpos
      exact mul_le_mul_of_nonneg_left (hLpow msl (le_max_right _ _)) hCsl.le
    have hS1 := hSw1.trans hM1
    have hS2 := hSw2.trans hM2
    have hm0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left hS1 hm0
    have h5 := mul_le_mul_of_nonneg_left hS2 hm0
    have h6 : 0 ≤ (Cs + Csl) * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hL0 _)) hkpos) hX0
    have hcard : ((P1.image D.grp ∪ P2.image D.grp).card : ℝ) * xg ≤
        (((P1.image D.grp).card : ℝ) + ((P2.image D.grp).card : ℝ)) * xg :=
      mul_le_mul_of_nonneg_right hU hxg0.le
    have hid1 : (((P1.image D.grp).card : ℝ) + ((P2.image D.grp).card : ℝ)) * xg =
        3 * (((P1.image D.grp).card : ℝ) * (xg / 3)) + 3 * (((P2.image D.grp).card : ℝ) * (xg / 3)) := by
      ring
    have hid2 : 3 * ((m₀ : ℝ) * (Cs * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N) +
        (m₀ : ℝ) * (Csl * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N)) =
        3 * (m₀ : ℝ) * ((Cs + Csl) * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N) := by
      ring
    have hid3 : 3 * ((m₀ : ℝ) + 1) * (Cs + Csl) * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N =
        3 * (m₀ : ℝ) * ((Cs + Csl) * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N) +
        3 * ((Cs + Csl) * logScale N ^ max ms msl * D.k * sc (ed0 + 2 * cStar * eP) N) := by
      ring
    have hc1' : ((P1.image D.grp).card : ℝ) * (xg / 3) ≤ m₀ * ∑ k, w k := hc1
    have hc2' : ((P2.image D.grp).card : ℝ) * (xg / 3) ≤ m₀ * ∑ k, sw k := hc2
    linarith [hcard, hid1, hid2, hid3, h4, h5, h6, hc1', hc2']
  · intro j hjp hAj hnot
    have hAc : xc ≤ H.Amax D t j := hxcg.trans hAj
    obtain ⟨hucI, hucA⟩ := rch_cr_spec D hD hN2 H hrange t xc ht htf j ⟨t, ⟨ht, le_rfl⟩, hAc⟩
    obtain ⟨hugI, hugA⟩ := rch_cr_spec D hD hN2 H hrange t xg ht htf j ⟨t, ⟨ht, le_rfl⟩, hAj⟩
    obtain ⟨j₁, hj₁, hj₁A⟩ := rta_exists_sup D H j _ xc hucA
    obtain ⟨j₂, hj₂, hj₂A⟩ := rta_exists_sup D H j _ xg hugA
    set uc := rch_cr D H t xc j with huc
    set ug := rch_cr D H t xg j with hug
    have hucI' : uc ∈ Icc 0 t := hucI
    have hugI' : ug ∈ Icc 0 t := hugI
    have hu0 : 0 ≤ uc := hucI'.1
    have hg1 := rh_grp D hD H hj₁
    have hg2 := rh_grp D hD H hj₂
    have hk1 : D.kind j₁ = .primary := hg1.1.trans hjp
    have hk2 : D.kind j₂ = .primary := hg2.1.trans hjp
    have hA2t : H.Amax D t j₂ = H.Amax D t j := hg2.2.2.1 t
    have hucj₂ : rch_cr D H t xc j₂ = uc := rch_cr_grp D H t xc hg2.2.2.1
    have hugj₂ : rch_cr D H t xg j₂ = ug := rch_cr_grp D H t xg hg2.2.2.1
    have hbad1 : j₂ ∈ P1 → False := fun hm =>
      hnot (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j₂, hm, hg2.2.1⟩))
    have hbad2 : j₂ ∈ P2 → False := fun hm =>
      hnot (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j₂, hm, hg2.2.1⟩))
    have hug_le : ug ≤ H.entry D j₂ := by
      by_contra hlt
      push_neg at hlt
      have he0 := entry_nonneg D hO0 H hrange j₂
      have hmem : H.entry D j₂ ∈ Icc 0 t := ⟨he0, hlt.le.trans hugI'.2⟩
      have h1 : H.Amax D (H.entry D j₂) j < xg := rch_cr_below D H t xg j hmem hlt
      have h2 : H.A D (H.entry D j₂) j₂ = H.A D ug j₂ := by
        rw [← rch_A_min D H ug j₂, min_eq_right hlt.le]
      have h3 := rta_le_amax D H hj₂ (H.entry D j₂)
      linarith
    have hsug : min (H.entry D j₂) (min t ug) = ug :=
      le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
        (le_min hug_le (le_min hugI'.2 le_rfl))
    have hcase : uc + Dp ≤ ug := by
      by_contra hlt
      push_neg at hlt
      have hs2 : s j₂ = ug := by
        rw [hsdef j₂, hugj₂, hucj₂]
        exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
          (le_min hugI'.2 (le_min le_rfl hlt.le))
      have hw2 : xg / 3 ≤ w j₂ := by
        rw [hwdef j₂, if_pos hk2, hs2]
        linarith
      exact hbad1 ((hP1 j₂).2 ⟨hk2, by rw [hA2t]; exact hAj, hw2⟩)
    have hs2' : s j₂ = uc + Dp := by
      rw [hsdef j₂, hugj₂, hucj₂]
      exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
        (le_min (hcase.trans hugI'.2) (le_min hcase le_rfl))
    have hw2' : w j₂ < xg / 3 := by
      by_contra hge
      push_neg at hge
      exact hbad1 ((hP1 j₂).2 ⟨hk2, by rw [hA2t]; exact hAj, hge⟩)
    have hσj₂ : σ j₂ = ug := by rw [hσdef j₂, hugj₂]; exact hsug
    have hsw2 : sw j₂ < xg / 3 := by
      by_contra hge
      push_neg at hge
      exact hbad2 ((hP2 j₂).2 ⟨hk2, by rw [hA2t]; exact hAj, hge⟩)
    -- the integrands for the label `j₂`
    set f2 : ℝ → ℝ := fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j₂ ≤ D.bj j₂), D.F u i j₂ with hf2
    set sl2 : ℝ → ℝ := fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j₂ ≤ D.bj j₂ ∧
      ‖(D.γ u i).2 - (D.bar u j₂).2‖ ≤ Uc N false g), D.F u i j₂ with hsl2
    set fa2 : ℝ → ℝ := fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j₂ ≤ D.bj j₂ ∧
      Uc N false g < ‖(D.γ u i).2 - (D.bar u j₂).2‖), D.F u i j₂ with hfa2
    have hsplit2 : ∀ u, f2 u = sl2 u + fa2 u := fun u => rta_split D H j₂ u (Uc N false g)
    have hsl2nn : ∀ u, 0 ≤ sl2 u := fun u => Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j₂
    have hIsl2 : ∀ a b, a ∈ Icc 0 D.tf → b ∈ Icc 0 D.tf → a ≤ b → IntervalIntegrable sl2 volume a b :=
      fun a b ha hb hab => rta_int_lo D hD hpad hN2 H j₂ (Uc N false g) ha hb hab
    have hIfa2 : ∀ a b, a ∈ Icc 0 D.tf → b ∈ Icc 0 D.tf → a ≤ b → IntervalIntegrable fa2 volume a b :=
      fun a b ha hb hab => rta_int_hi D hD hpad hN2 H j₂ (Uc N false g) ha hb hab
    have h0tf : (0 : ℝ) ∈ Icc 0 D.tf := ⟨le_rfl, hO0⟩
    have hugtf : ug ∈ Icc 0 D.tf := ⟨hugI'.1, hugI'.2.trans htf⟩
    have hxtf : uc + Dp ∈ Icc 0 D.tf := ⟨by linarith, (hcase.trans hugI'.2).trans htf⟩
    have hAug : H.A D ug j₂ = ∫ u in (0 : ℝ)..ug, f2 u := by
      rw [rch_A_eq D H hO0 hrange j₂ ug hugI'.1, min_eq_left hug_le] <;> rfl
    have hAux : H.A D (uc + Dp) j₂ = ∫ u in (0 : ℝ)..(uc + Dp), f2 u := by
      rw [rch_A_eq D H hO0 hrange j₂ (uc + Dp) (by linarith), min_eq_left (hcase.trans hug_le)] <;> rfl
    have hsplit_ug := rta_split_int f2 sl2 fa2 0 ug hsplit2 (hIsl2 0 ug h0tf hugtf hugI'.1)
      (hIfa2 0 ug h0tf hugtf hugI'.1)
    have hsplit_x := rta_split_int f2 sl2 fa2 0 (uc + Dp) hsplit2 (hIsl2 0 _ h0tf hxtf (by linarith))
      (hIfa2 0 _ h0tf hxtf (by linarith))
    have hsl2_x : 0 ≤ ∫ u in (0 : ℝ)..(uc + Dp), sl2 u :=
      intervalIntegral.integral_nonneg (by linarith) (fun u _ => hsl2nn u)
    have hfa2_x : ∫ u in (0 : ℝ)..(uc + Dp), fa2 u < xg / 3 := by
      have hAx : H.A D (uc + Dp) j₂ = w j₂ := by rw [hwdef j₂, if_pos hk2, hs2']
      linarith
    have hSl : ∫ u in (0 : ℝ)..ug, sl2 u < xg / 3 := by
      have h := hsw2
      rw [hswdef j₂, if_pos hk2, hσj₂] at h
      exact h
    have hfa2_ug : xg * (2 / 3) < ∫ u in (0 : ℝ)..ug, fa2 u := by
      linarith
    have hwin : xg / 3 ≤ ∫ u in (uc + Dp)..ug, fa2 u := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hIfa2 0 (uc + Dp) h0tf hxtf (by linarith)) (hIfa2 (uc + Dp) ug hxtf hugtf hcase)
      linarith
    obtain ⟨l, hl1, hl2, hl3⟩ := hdy f N hNd hN2 D hζD hR H hH n t hP false g hgL hg j₂ hk2
      (uc + Dp) ug (by linarith) hcase hugI'.2 (xg / 3) hwin (by positivity)
    have hCL : 0 ≤ C1d * logScale N := mul_nonneg (by linarith) hL0
    have hden : 0 < C1d * logScale N := mul_pos (by linarith) (by linarith)
    have hA_eq : xg / (3 * C1d * logScale N) = xg / 3 / (C1d * logScale N) := by
      rw [div_div, mul_assoc]
    refine ⟨⟨j₂, hj₂, hcase, hugI'.2, hug_le, l, ?_, hl2, ?_⟩, ?_⟩
    · have e : (3 : ℝ) * C1d * logScale N = 3 * (C1d * logScale N) := by ring
      rw [e]
      linarith
    · rw [hA_eq]; exact hl3
    · -- the alternatives (B) and (C) for the label `j₁` of the group
      have hm1 : 0 ≤ min uc (H.entry D j₁) := le_min hu0 (entry_nonneg D hO0 H hrange j₁)
      have hm1tf : min uc (H.entry D j₁) ∈ Icc 0 D.tf :=
        ⟨hm1, (min_le_left _ _).trans (hucI'.2.trans htf)⟩
      set f1 : ℝ → ℝ := fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j₁ ≤ D.bj j₁), D.F u i j₁ with hf1
      set sl1 : ℝ → ℝ := fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j₁ ≤ D.bj j₁ ∧
        ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true g), D.F u i j₁ with hsl1
      set fa1 : ℝ → ℝ := fun u => ∑ i ∈ (H.cur D u).filter (fun i => D.r u i j₁ ≤ D.bj j₁ ∧
        Uc N true g < ‖(D.γ u i).2 - (D.bar u j₁).2‖), D.F u i j₁ with hfa1
      have hsplit1 : ∀ u, f1 u = sl1 u + fa1 u := fun u => rta_split D H j₁ u (Uc N true g)
      have hfa1nn : ∀ u, 0 ≤ fa1 u := fun u => Finset.sum_nonneg fun i _ => rg_F_nonneg D u i j₁
      have hIsl1 : ∀ a b, a ∈ Icc 0 D.tf → b ∈ Icc 0 D.tf → a ≤ b → IntervalIntegrable sl1 volume a b :=
        fun a b ha hb hab => rta_int_lo D hD hpad hN2 H j₁ (Uc N true g) ha hb hab
      have hIfa1 : ∀ a b, a ∈ Icc 0 D.tf → b ∈ Icc 0 D.tf → a ≤ b → IntervalIntegrable fa1 volume a b :=
        fun a b ha hb hab => rta_int_hi D hD hpad hN2 H j₁ (Uc N true g) ha hb hab
      have hA1 : H.A D uc j₁ = ∫ u in (0 : ℝ)..(min uc (H.entry D j₁)), f1 u :=
        rch_A_eq D H hO0 hrange j₁ uc hucI'.1
      have hsplitm := rta_split_int f1 sl1 fa1 0 (min uc (H.entry D j₁)) hsplit1
        (hIsl1 0 _ h0tf hm1tf hm1) (hIfa1 0 _ h0tf hm1tf hm1)
      have hdisj : (∃ j₁ ∈ D.grp j, ∃ l : ℕ, (l : ℝ) ≤ 3 * C1d * logScale N ∧
            (2 : ℝ) ^ l * (Uc N true g / 2) ≤ (N : ℝ) ^ 5 ∧
            sc (eD cStar) N / (3 * C1d * logScale N) ≤
              H.shellImpulse D ((2 : ℝ) ^ l * (Uc N true g / 2)) 0 uc j₁) ∨
          (∃ j₁ ∈ D.grp j, ∃ u ∈ Ico 0 uc, u ≤ H.entry D j₁ ∧
            ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true g) := by
        by_cases hB : xc / 2 ≤ ∫ u in (0 : ℝ)..uc, fa1 u
        · left
          obtain ⟨l1, hl1', hl2', hl3'⟩ := hdy f N hNd hN2 D hζD hR H hH n t hP true g hgL hg j₁ hk1
            0 uc le_rfl hu0 hucI'.2 (xc / 2) hB (by positivity)
          have hden1 : 0 < 2 * (C1d * logScale N) := mul_pos two_pos hden
          refine ⟨j₁, hj₁, l1, ?_, hl2', ?_⟩
          · have e : (3 : ℝ) * C1d * logScale N = 3 * (C1d * logScale N) := by ring
            rw [e]
            linarith
          · calc sc (eD cStar) N / (3 * C1d * logScale N)
                ≤ xc / (2 * (C1d * logScale N)) := by
                  apply div_le_div_of_nonneg_left hxc0.le hden1
                  have e : (3 : ℝ) * C1d * logScale N = 3 * (C1d * logScale N) := by ring
                  rw [e]
                  linarith only [hCL]
              _ = xc / 2 / (C1d * logScale N) := (div_div _ _ _).symm
              _ ≤ _ := hl3'
        · right
          push_neg at hB
          refine ⟨j₁, hj₁, ?_⟩
          by_contra hne
          push_neg at hne
          have hfa_le : ∫ u in (0 : ℝ)..(min uc (H.entry D j₁)), fa1 u ≤ ∫ u in (0 : ℝ)..uc, fa1 u :=
            rta_mono_upper fa1 hfa1nn hm1 (min_le_left _ _) (hIfa1 0 uc h0tf ⟨hu0, hucI'.2.trans htf⟩ hu0)
          have hA1' : xc ≤ ∫ u in (0 : ℝ)..(min uc (H.entry D j₁)), f1 u := by
            rw [← hA1]; exact hj₁A
          have hpos : xc / 2 < ∫ u in (0 : ℝ)..(min uc (H.entry D j₁)), sl1 u := by
            linarith [hsplitm]
          have hzero : ∫ u in (0 : ℝ)..(min uc (H.entry D j₁)), sl1 u = 0 := by
            have hae : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Set.uIoc (0 : ℝ) (min uc (H.entry D j₁)) →
                sl1 u = (fun _ => (0 : ℝ)) u := by
              filter_upwards [measure_eq_zero_iff_ae_notMem.1
                (measure_singleton (min uc (H.entry D j₁)))] with u hu hmem
              rw [Set.uIoc_of_le hm1] at hmem
              have hum : u < min uc (H.entry D j₁) :=
                lt_of_le_of_ne hmem.2 (fun h => hu (Set.mem_singleton_iff.2 h))
              show sl1 u = 0
              apply Finset.sum_eq_zero
              intro i hi
              rw [Finset.mem_filter] at hi
              exfalso
              have hlt := hne u ⟨hmem.1.le, lt_of_lt_of_le hum (min_le_left _ _)⟩
                (hum.le.trans (min_le_right _ _)) i hi.1
              linarith [hi.2.2]
            rw [intervalIntegral.integral_congr_ae hae]
            simp
          linarith
      exact hdisj

end ChaosF.Proofs
