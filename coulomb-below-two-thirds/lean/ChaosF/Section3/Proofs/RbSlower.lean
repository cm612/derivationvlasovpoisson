module

public import ChaosF.Section3.Proofs.RbList
public import ChaosF.Section3.Proofs.RbDyad
public import ChaosF.Section3.Proofs.RbLow2
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.RegBasicSum
public import ChaosF.Section3.Proofs.ForestGridDom
public import ChaosF.Section3.Proofs.EncCountC
public import ChaosF.Section3.Proofs.ConcBuild
public import ChaosF.Section3.Proofs.RbTriA

/-! # Part F, Section 3: the slow primary groups of `reach_bound` (prefix `rch_`)

`rch_slower`: the groups of primary labels in reach at a level `g ≥ c` which receive an impulse at the
dyadic speed `U_{c,2}(g)` (from the list of `rch_list`) and whose launch velocity is near a centre of
`rch_VelStmt` or near a launch velocity of the prefix, are counted by the second forest estimate
`ForestOK₁` (hypothesis) with `Vs` the centres and the prefix launch velocities.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- Entries are at most the time `u` on the current set (for `u ≥ 0`). -/
lemma rsl_entry_le (D : Block N) (H : Entries N) (hH : H.IsHistory D) {i : Fin N} {u : ℝ}
    (hu : 0 ≤ u) (hi : i ∈ H.cur D u) : H.entry D i ≤ u := by
  unfold Entries.entry
  split_ifs with hiO
  · exact hu
  · unfold Entries.cur at hi
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range] at hi
    rcases hi with hO | ⟨k, ⟨hk, htk⟩, hik⟩
    · exact absurd hO hiO
    · refine le_trans (csInf_le ?_ (Or.inr ⟨k, hk, hik, rfl⟩)) htk
      refine ⟨0, fun x hx => ?_⟩
      rcases hx with hx | ⟨m, hm, -, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        linarith [(hH.range k hk).1, (hH.range k hk).2]
      · exact (hH.range m hm).1

set_option maxHeartbeats 790000 in
/-- **The slow primary groups** (`rch_slower`), with the constants of the statement. -/
theorem rch_slower (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hV : rch_VelStmt ζ hζ T pad Cf cf m₀ m₁) (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m₂ : ℕ, 5 ≤ m₂ ∧ ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∀ C₁ : ℝ, 1 ≤ C₁ →
      ∃ Ks₀ Λ₀ : ℝ, 0 < Ks₀ ∧ 0 < Λ₀ ∧ ∀ m : ℕ, m₂ ≤ m → ∀ Ks : ℝ, Ks₀ ≤ Ks → ∀ Cs : ℝ,
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ForestOK₁ D.φ D.t₀ D.β D.k (D.γ 0) m m₀ Ks (Λ₀ * logScale N ^ m) Cs →
      ∀ g : ℝ, IsLevel N g → cStar ≤ g → ∀ l : ℕ, (2 : ℝ) ^ l * (Uc N false g / 2) ≤ (N : ℝ) ^ 5 →
      ∀ 𝒯 : Finset (Finset (Fin N)),
        (∀ S ∈ 𝒯, ∃ j, S = D.grp j ∧ D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j ∧
          (∃ j₂ ∈ S, ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ t ∧ t₂ ≤ H.entry D j₂ ∧
            sc (eD g) N / (C₁ * logScale N) ≤
              H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2)) t₁ t₂ j₂) ∧
          ∃ j₁ ∈ S, ∃ u ∈ Ico 0 t, u ≤ H.entry D j₁ ∧
            ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true g) →
        (𝒯.card : ℝ) ≤ Cs * D.k * sc (max (2 * cStar - g) 0 * eP) N := by
  classical
  obtain ⟨ml, hL⟩ := rch_list ζ hζ T pad Cf cf m₀ m₁ hW
  obtain ⟨Npad, hPad⟩ := mk_pad pad hpadpos
  have hδ : (0 : ℝ) < rch_delta := by unfold rch_delta; norm_num
  refine ⟨max (ml + 1) 5, le_max_right _ _, fun K CR hK hCR C₁ hC₁ => ?_⟩
  obtain ⟨Cl, Kp, hCl, hKp, N₀l, hLN⟩ := hL K CR hK hCR
  obtain ⟨c, hc, mV, N₀V, hVc⟩ := hV K CR (rch_delta / 2) hK hCR (by linarith)
  obtain ⟨N₁, hN₁⟩ := fo_rpow_ge (2 * |Cf|) rch_delta hδ
  refine ⟨max Kp 102, Cl * C₁, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    mul_pos hCl (by linarith), fun m hm Ks hKs Cs => ?_⟩
  have hm5 : 5 ≤ m := le_trans (le_max_right _ _) hm
  have hmL : ml + 1 ≤ m := le_trans (le_max_left _ _) hm
  have hKp' : Kp ≤ Ks := le_trans (le_max_left _ _) hKs
  have h102 : (102 : ℝ) ≤ Ks := by
    have h1 : (102 : ℝ) ≤ max Kp 102 := le_max_right _ _
    have h2 : max Kp 102 ≤ Ks := by exact_mod_cast hKs
    linarith
  refine ⟨max (max N₀l N₀V) (max (max N₁ Npad) 200), fun f N hN hN2 D hζD hR H hH n t hP hF g hg hcg
    l hl 𝒯 hT => ?_⟩
  have hN' := hN
  simp only [max_le_iff] at hN'
  obtain ⟨⟨hNl, hNV⟩, ⟨hN1', hNpad⟩, h200⟩ := hN'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h200' : (200 : ℝ) ≤ N := by exact_mod_cast h200
  have hLpos : 0 < logScale N := by linarith [ro_logScale_ge hN2]
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN2
  have hPh := hR.physical
  have hC := hR.data
  have hpad : D.tf < pad := lt_of_le_of_lt hPh.range.2 (hPad N hNpad hN2)
  have hcurT : t ≤ D.tf := hP.1.2.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  have hk0 : 0 ≤ D.k := le_trans (Nat.cast_nonneg _) hP.2.1
  have hgE : g ≤ EStar := hg.1.2
  have hn7a := rch_n7a g ⟨hcg, hgE⟩
  have hn7b := rch_n7b g ⟨hcg, hgE⟩
  have hn7c := rch_n7c g ⟨hcg, hgE⟩
  have hUt : Uc N true g = sc (-(v1 g) * eP) N := by simp [Uc]
  have hUf : Uc N false g = sc (-(v2 g) * eP) N := by simp [Uc]
  have hUcpos : 0 < Uc N true g := by rw [hUt]; exact rch_sc_pos N hN2 _
  have hUcle : Uc N true g ≤ 1 := (rch_Uc_bounds N (by omega) true g hcg hgE).2
  -- the centres (velocity lemma) with R = U_{c,1}(g)
  have hR1 : (N : ℝ) ^ (rch_delta / 2) * sc eW N ≤ Uc N true g := by
    rw [hUt]
    have e : (N : ℝ) ^ (rch_delta / 2) * sc eW N = sc (rch_delta / 2 + eW) N := by
      rw [← rch_sc_mul N hN2]; rfl
    rw [e]
    exact rch_sc_mono N (by omega) (by linarith)
  have hR2 : Uc N true g ≤ (N : ℝ) ^ (-(rch_delta / 2)) := by
    rw [hUt]
    exact rch_sc_mono N (by omega) (by linarith)
  obtain ⟨Q, hQc, hQn, hQv⟩ := hVc f N hNV hN2 D hζD hR H hH n t hP (Uc N true g) hR1 hR2
  -- the lists (rch_list) for the labels of the groups
  have hAp : 0 < sc (eD g) N / (C₁ * logScale N) :=
    div_pos (rch_sc_pos N hN2 _) (mul_pos (by linarith) hLpos)
  have hc1 : ∀ S : Finset (Fin N), ∃ x : Fin N, ∃ a b : ℝ, S ∈ 𝒯 →
      (x ∈ S ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ t ∧ b ≤ H.entry D x ∧
        sc (eD g) N / (C₁ * logScale N) ≤ H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2)) a b x) := by
    intro S
    by_cases hS : S ∈ 𝒯
    · obtain ⟨j, -, -, -, ⟨j₂, hj₂, a, b, h1, h2, h3, h4, h5⟩, -⟩ := hT S hS
      exact ⟨j₂, a, b, fun _ => ⟨hj₂, h1, h2, h3, h4, h5⟩⟩
    · exact ⟨⟨0, by omega⟩, 0, 0, fun h => absurd h hS⟩
  choose x a b hx using hc1
  have hdat : ∀ S ∈ 𝒯, ∃ j, S = D.grp j ∧ D.kind j = .primary ∧ sc (eD g) N ≤ H.Amax D t j ∧
      ∃ j₁ ∈ S, ∃ u ∈ Ico 0 t, u ≤ H.entry D j₁ ∧
        ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true g := fun S hS => by
    obtain ⟨j, h1, h2, h3, -, h5⟩ := hT S hS
    exact ⟨j, h1, h2, h3, h5⟩
  have hgx : ∀ S ∈ 𝒯, D.grp (x S) = S := by
    intro S hS
    obtain ⟨j, hjS, -⟩ := hdat S hS
    have hxj : x S ∈ D.grp j := hjS ▸ (hx S hS).1
    exact (rh_grp_eq D hxj).trans hjS.symm
  have hJ : ∀ y ∈ 𝒯.image x, D.kind y = .primary ∧ 0 ≤ a (D.grp y) ∧ a (D.grp y) ≤ b (D.grp y) ∧
      b (D.grp y) ≤ t ∧ b (D.grp y) ≤ H.entry D y ∧
      sc (eD g) N / (C₁ * logScale N) ≤ H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false g / 2))
        (a (D.grp y)) (b (D.grp y)) y := by
    intro y hy
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hxS, h1, h2, h3, h4, h5⟩ := hx S hS
    obtain ⟨j, hjS, hprim, -⟩ := hdat S hS
    have hg' : D.grp (x S) = S := hgx S hS
    refine ⟨(rh_kind_eq D (hg'.trans hjS)).trans hprim, ?_⟩
    simp only [hg']
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨Lst, hLc, hLp, hLh⟩ := hLN f N hNl hN2 D hζD hR H hH n t hP false g hg hcg l hl
    (sc (eD g) N / (C₁ * logScale N)) hAp (𝒯.image x) (fun y => a (D.grp y)) (fun y => b (D.grp y)) hJ
  -- the card of the list against the forest size
  have hch0 : 0 ≤ charge N := by unfold charge; positivity
  have hεpos : 0 < D.ε := Real.rpow_pos_of_pos (by linarith) _
  have hscS : scS D.β N ^ 2 = charge N / D.ε := by
    show Real.sqrt (charge N / D.ε) ^ 2 = _
    rw [Real.sq_sqrt (div_nonneg hch0 hεpos.le)]
  have hTr : Tr false g = S3.T2 g := by simp [Tr]
  rw [hTr] at hLc
  have hDg : 0 < sc (eD g) N := rch_sc_pos N hN2 _
  have hS2 : 0 < sc (S3.T2 g * eP) N := rch_sc_pos N hN2 _
  have hUc' : 0 < Uc N false g := by rw [hUf]; exact rch_sc_pos N hN2 _
  have hUnn : 0 ≤ (2 : ℝ) ^ l * (Uc N false g / 2) :=
    mul_nonneg (pow_nonneg two_pos.le _) (div_nonneg hUc'.le two_pos.le)
  have hMpos : 0 < min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)) :=
    lt_min one_pos (mul_pos (pow_pos two_pos l) (half_pos hUc')) 
  have hY0 : 0 ≤ D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N / (sc (eD g) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2))) :=
    div_nonneg (mul_nonneg (mul_nonneg hk0 (div_nonneg hch0 hεpos.le)) hS2.le) (mul_nonneg hDg.le hMpos.le)
  have hA_eq : D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N / (sc (eD g) N / (C₁ * logScale N) * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))
      = C₁ * logScale N * (D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N / (sc (eD g) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))) := by
    have hC1 : C₁ ≠ 0 := by linarith
    have hLne : logScale N ≠ 0 := hLpos.ne'
    have hDne : sc (eD g) N ≠ 0 := hDg.ne'
    have hMne : min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)) ≠ 0 := hMpos.ne'
    field_simp
  have hLbound : (Lst.card : ℝ) ≤ (Cl * C₁ * logScale N ^ m) * (D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N /
      (sc (eD g) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))) := by
    have hCC : 0 ≤ Cl * C₁ := (mul_pos hCl (by linarith)).le
    calc (Lst.card : ℝ) ≤ Cl * logScale N ^ ml * (D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N /
          (sc (eD g) N / (C₁ * logScale N) * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))) := hLc
      _ = Cl * logScale N ^ ml * (C₁ * logScale N) * (D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N /
          (sc (eD g) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))) := by rw [hA_eq]; ring
      _ ≤ Cl * C₁ * logScale N ^ m * (D.k * (charge N / D.ε) * sc (S3.T2 g * eP) N /
          (sc (eD g) N * min 1 ((2 : ℝ) ^ l * (Uc N false g / 2)))) := by
        apply mul_le_mul_of_nonneg_right _ hY0
        have hp : logScale N ^ (ml + 1) ≤ logScale N ^ m := pow_le_pow_right₀ hL1 hmL
        have : Cl * logScale N ^ ml * (C₁ * logScale N) = Cl * C₁ * logScale N ^ (ml + 1) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hp hCC
  have hLcard : (Lst.card : ℝ) ≤ forestListSize D.β N D.k g ((2 : ℝ) ^ l * (sc (-(v2 g) * eP) N / 2))
      (Cl * C₁ * logScale N ^ m) := by
    rw [← hUf]
    unfold forestListSize
    rw [hscS]
    exact hLbound
  have hJ2 : Jr N false g = J2 N g := by simp [Jr]
  have hth : thetaR N false g = theta2 N g := by simp [thetaR, theta2, Tr]
  have hUU : (2 : ℝ) ^ l * (sc (-(v2 g) * eP) N / 2) = (2 : ℝ) ^ l * (Uc N false g / 2) := by rw [hUf]
  have hLstF : ∀ τ ∈ Lst, ForestTube N g Ks ((2 : ℝ) ^ l * (sc (-(v2 g) * eP) N / 2)) m τ := by
    intro τ hτ
    obtain ⟨⟨z, hz, hpath⟩, h0, hsum, hlen, hB, hU⟩ := hLp τ hτ
    rw [hUU]
    have hX0 : 0 ≤ theta2 N g * sc eW N / J2 N g :=
      div_nonneg (mul_nonneg (rch_sc_pos N hN2 _).le (rch_sc_pos N hN2 _).le) (rch_sc_pos N hN2 _).le
    refine ⟨⟨z, le_trans hz (pow_le_pow_right₀ hN1 (by omega)), hpath⟩, ⟨h0, ?_, hsum, ?_⟩,
      ⟨?_, ?_⟩, hU⟩
    · rw [hlen, hth]
      exact div_nonneg (rch_sc_pos N hN2 _).le (le_trans zero_le_one (le_max_left _ _))
    · rw [hlen, hth]
    · rw [hB, hth, hJ2]
      exact mul_nonneg hKp.le hX0
    · rw [hB, hth, hJ2]
      exact mul_le_mul_of_nonneg_right hKp' hX0
  have hmono : ∀ τ : VisitTest, 0 ≤ τ.U → ∀ (u : ℝ) (z : Phase),
      τ.Hit D.φ D.t₀ Kp u z → τ.Hit D.φ D.t₀ Ks u z := by
    intro τ hU u z h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hKp' hU)⟩
  have hUnnL : ∀ τ ∈ Lst, 0 ≤ τ.U := by
    intro τ hτ
    rw [(hLp τ hτ).2.2.2.2.2]
    exact hUnn
  -- the velocity set
  have hAmaxO : ∀ j ∈ D.O, H.Amax D t j ≤ 0 := by
    intro j hj
    unfold Entries.Amax
    apply csSup_le
    · exact ⟨H.A D t j, ⟨j, grp_self D j, rfl⟩⟩
    · rintro _ ⟨k, hk, rfl⟩
      show H.A D t k ≤ 0
      rw [rg_A_omit D H ht0 (hPh.omitted j hj hk)]
  set Vs : Finset Pos := Q.filter (fun q => ‖q‖ ≤ (N : ℝ) ^ m) ∪
    (H.before D n).image (fun l => (D.γ 0 l).2) with hVsdef
  have hVsc : (Vs.card : ℝ) ≤ 2 * D.k := by
    have h1 : (Vs.card : ℝ) ≤ (Q.card : ℝ) + ((H.before D n).card : ℝ) := by
      exact_mod_cast ((Finset.card_union_le _ _).trans
        (add_le_add (Finset.card_filter_le _ _) Finset.card_image_le))
    have h2 : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have h3 : (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k := hQc
    have h4 : ((H.before D n).card : ℝ) ≤ D.k := hP.2.1
    nlinarith
  have hVsn : ∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ m := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact (Finset.mem_filter.1 h).2
    · obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 h
      exact ((norm_snd_le _).trans (hR.box l')).trans (pow_le_pow_right₀ hN1 (by omega : 2 ≤ m))
  have hgood : ∀ S ∈ 𝒯, IsTreeSet D.φ D.t₀ (D.γ 0) m₀ S ∧
      ∃ v ∈ Vs, Qualifies D.φ D.t₀ (D.γ 0) g Ks Lst S v := by
    intro S hS
    obtain ⟨j, hjS, hprim, hAm, j₁, hj₁, u, hu, hue, i, hi, hiv⟩ := hdat S hS
    have hjO : j ∉ D.O := by
      intro hjO
      have := hAmaxO j hjO
      have := rch_sc_pos N hN2 (eD g)
      linarith
    have hTree : IsTreeSet D.φ D.t₀ (D.γ 0) m₀ S := by
      subst hjS
      exact ⟨⟨j, grp_self D j⟩, hR.ref.size j hjO, cc_group_connected D.φ D.t₀ (D.γ 0) j⟩
    refine ⟨hTree, ?_⟩
    have hiB : i ∈ H.before D n := (ec_cur_sub hH hP.1 hu.2) hi
    have hiE : H.entry D i ≤ u := rsl_entry_le D H hH hu.1 hi
    have hu_tf : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.le.trans hcurT⟩
    have hbar0 : ‖(D.bar u j₁).2 - (D.bar 0 j₁).2‖ ≤ Cf * u := rg_bar_vel_change D hPh hpad hC j₁ hu_tf
    rw [rg_bar_zero D hPh hpad j₁] at hbar0
    have hCfU : Cf * u ≤ Uc N true g := by
      have e1 : Cf * u ≤ |Cf| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu.1
      have e2 : |Cf| * u ≤ |Cf| * (2 * sc eH N) :=
        mul_le_mul_of_nonneg_left (hu.2.le.trans (hcurT.trans hPh.range.2)) (abs_nonneg _)
      have e3 : (2 * |Cf|) * sc eH N ≤ (N : ℝ) ^ rch_delta * sc eH N :=
        mul_le_mul_of_nonneg_right (hN₁ N hN1') (rch_sc_pos N hN2 _).le
      have e4 : (N : ℝ) ^ rch_delta * sc eH N ≤ Uc N true g := by
        rw [hUt]
        have e : (N : ℝ) ^ rch_delta * sc eH N = sc (rch_delta + eH) N := by
          rw [← rch_sc_mul N hN2]; rfl
        rw [e]
        exact rch_sc_mono N (by omega) (by linarith)
      nlinarith
    have hbar : ‖(D.γ 0 j₁).2 - (D.bar u j₁).2‖ ≤ Uc N true g := by
      rw [norm_sub_rev]
      linarith
    have hd2 : ‖(D.γ 0 j₁).2 - (D.γ u i).2‖ ≤ 2 * Uc N true g := by
      have e1 := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 j₁).2 (D.bar u j₁).2 (D.γ u i).2
      rw [norm_sub_rev (D.bar u j₁).2 (D.γ u i).2] at e1
      linarith
    have hg0 : ∃ j₂ : Fin N, j₂ ∈ S := ⟨j₁, hj₁⟩
    rcases hQv u ⟨hu.1, hu.2.le⟩ i hiB hiE with ⟨q, hq, hqd⟩ | ⟨l', hl', -, hld⟩
    · have hdq : ‖(D.γ 0 j₁).2 - q‖ ≤ 102 * Uc N true g := by
        have e := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 j₁).2 (D.γ u i).2 q
        linarith
      have hqN : ‖q‖ ≤ (N : ℝ) ^ m := by
        have e := norm_sub_le (D.γ 0 j₁).2 ((D.γ 0 j₁).2 - q)
        rw [sub_sub_cancel] at e
        have ha : ‖(D.γ 0 j₁).2‖ ≤ (N : ℝ) ^ 2 := (norm_snd_le _).trans (hR.box j₁)
        have hpowN : (N : ℝ) ^ 2 + 102 ≤ (N : ℝ) ^ 3 := by nlinarith
        have hN3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ m := pow_le_pow_right₀ hN1 (by omega)
        linarith
      refine ⟨q, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hq, hqN⟩), ?_, ?_⟩
      · refine ⟨j₁, hj₁, ?_⟩
        rw [← hUt]
        calc ‖(D.γ 0 j₁).2 - q‖ ≤ 102 * Uc N true g := hdq
          _ ≤ Ks * Uc N true g := mul_le_mul_of_nonneg_right h102 hUcpos.le
      · obtain ⟨τ, hτ, u', -, hh⟩ := hLh (x S) (Finset.mem_image_of_mem x hS)
        exact ⟨x S, (hx S hS).1, τ, hτ, u', hmono τ (hUnnL τ hτ) u' _ hh⟩
    · have hdl : ‖(D.γ 0 j₁).2 - (D.γ 0 l').2‖ ≤ 102 * Uc N true g := by
        have e := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 j₁).2 (D.γ u i).2 (D.γ 0 l').2
        linarith
      refine ⟨(D.γ 0 l').2, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl'), ?_, ?_⟩
      · refine ⟨j₁, hj₁, ?_⟩
        rw [← hUt]
        calc ‖(D.γ 0 j₁).2 - (D.γ 0 l').2‖ ≤ 102 * Uc N true g := hdl
          _ ≤ Ks * Uc N true g := mul_le_mul_of_nonneg_right h102 hUcpos.le
      · obtain ⟨τ, hτ, u', -, hh⟩ := hLh (x S) (Finset.mem_image_of_mem x hS)
        exact ⟨x S, (hx S hS).1, τ, hτ, u', hmono τ (hUnnL τ hτ) u' _ hh⟩
  have hdisj : ∀ S ∈ 𝒯, ∀ S' ∈ 𝒯, S ≠ S' → Disjoint S S' := by
    intro S hS S' hS' hne
    obtain ⟨j, hjS, -⟩ := hdat S hS
    obtain ⟨j', hjS', -⟩ := hdat S' hS'
    rw [Finset.disjoint_left]
    intro y hyS hyS'
    apply hne
    rw [hjS, hjS']
    rw [hjS] at hyS
    rw [hjS'] at hyS'
    exact (rh_grp_eq D hyS).symm.trans (rh_grp_eq D hyS')
  have hl' : (2 : ℝ) ^ l * (sc (-(v2 g) * eP) N / 2) ≤ (N : ℝ) ^ m := by
    rw [hUU]
    exact hl.trans (pow_le_pow_right₀ hN1 (by omega))
  exact hF g hg hcg l hl' Lst hLstF hLcard Vs hVsc hVsn 𝒯 hdisj hgood
