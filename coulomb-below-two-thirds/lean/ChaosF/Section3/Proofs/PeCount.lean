module

public import ChaosF.Section3.Proofs.RbLow
public import ChaosF.Section3.Proofs.RbTri
public import ChaosF.Section3.Proofs.RbNum
public import ChaosF.Section3.Proofs.ForestOneCount

/-! # Part F, Section 3: the counts of the entries by the velocity or the impulse rule (prefix `pe_`)

* `pe_count_med`: the medium labels whose group maximum reaches `D_{a*}` are at most `m₀ C L^m k N^{-δ}`; this uses the
  first clause of `mixed_impulse` at `α = a*` (`rch_MixedStmt`), with the exponent `charge/ε · H/h₀ ≤ d₀ N^{-δ}`
  (`rch_n1`), so that `m₀ M(a*) / D_{a*}` is small (the bound `rch_low_medium` with `2c` is too weak here).
* `pe_bd`: the bad groups `Bd` of `rch_tri` at the level `E_*`: at most `C L^m k N^{-δ}` of them (`rch_n9c`), together
  with the alternatives of `rch_tri` for the other primary groups.
* `pe_logpow_le`, `pe_absorb`: the logarithmic factor and the constant are absorbed into `N^{-c}`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- A constant times `N^{-a}` is at most `N^{-b}` for `b < a` and large `N`. -/
lemma pe_absorb (C : ℝ) {a b : ℝ} (hab : b < a) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → C * (N : ℝ) ^ (-a) ≤ (N : ℝ) ^ (-b) := by
  obtain ⟨N₁, h⟩ := fo_rpow_ge (max C 0) (a - b) (by linarith)
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hCQ : C ≤ (N : ℝ) ^ (a - b) := le_trans (le_max_left _ _) (h N hN)
  have e : (N : ℝ) ^ (-b) = (N : ℝ) ^ (-a) * (N : ℝ) ^ (a - b) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hp : 0 < (N : ℝ) ^ (-a) := Real.rpow_pos_of_pos hN0 _
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hCQ hp.le]

/-- The logarithmic factor is at most a power: `L^m ≤ C N^{δ/2}`. -/
lemma pe_logpow_le (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → logScale N ^ m ≤ C * (N : ℝ) ^ (δ / 2) := by
  set ε : ℝ := min 1 (δ / (2 * ((m : ℝ) + 1))) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεle : ε ≤ δ / (2 * ((m : ℝ) + 1)) := min_le_right _ _
  have hmε : (m : ℝ) * ε ≤ δ / 2 := by
    have h2 : ((m : ℝ) + 1) * ε ≤ δ / 2 := by
      calc ((m : ℝ) + 1) * ε ≤ ((m : ℝ) + 1) * (δ / (2 * ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hεle (by positivity)
        _ = δ / 2 := by field_simp
    nlinarith [hε0]
  refine ⟨(2 / ε) ^ m, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : 0 ≤ logScale N := by
    rw [fo_logScale]
    apply Real.log_nonneg
    linarith
  have hL : logScale N ≤ 2 / ε * (N : ℝ) ^ ε := by
    rw [fo_logScale]
    have h1 := Real.log_le_rpow_div (x := 2 * (N : ℝ)) (by positivity) hε0
    have h2 : (2 * (N : ℝ)) ^ ε ≤ 2 * (N : ℝ) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h22 : (2 : ℝ) ^ ε ≤ 2 := by
        calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
          _ = 2 := by simp
      nlinarith [Real.rpow_nonneg hN0.le ε]
    calc Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ ε / ε := h1
      _ ≤ (2 * (N : ℝ) ^ ε) / ε := div_le_div_of_nonneg_right h2 hε0.le
      _ = 2 / ε * (N : ℝ) ^ ε := by ring
  calc logScale N ^ m ≤ (2 / ε * (N : ℝ) ^ ε) ^ m := pow_le_pow_left₀ hL0 hL m
    _ = (2 / ε) ^ m * (N : ℝ) ^ (ε * m) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    _ ≤ (2 / ε) ^ m * (N : ℝ) ^ (δ / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hN1
        linarith

/-- **The medium labels reaching `D_{a*}`** (`pe_count_med`): their number is at most `m₀ C L^m k N^{-δ}`. -/
theorem pe_count_med (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
        ((Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j)).card : ℝ) ≤
          m₀ * (C * logScale N ^ m * D.k * sc (-rch_delta) N) := by
  obtain ⟨C, hC, m, N₀, h⟩ := hM K CR 1 hK hCR one_pos
  refine ⟨C, hC, m, N₀, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hD := hR.physical
  have hO0 : 0 ≤ D.tf := hD.range.1
  have hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf := hH.range
  have ht : 0 ≤ t := hP.1.2.1
  have hN1 : 1 ≤ N := by omega
  have hkpos : 0 ≤ D.k := le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hR.k_low
  have hLpos : 0 ≤ logScale N := rw_logScale_nonneg hN1
  have hβ := hD.beta
  have hmedM := (h f N hN hN2 D hζD hR H hH n t hP).1
  have hmedEq : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j =
      H.mixed D .medium (H.entry D) (fun _ _ _ => True) t := by
    unfold Entries.mixed
    apply Finset.sum_congr rfl
    intro j _
    rw [rch_A_eq D H hO0 hrange j t ht]
    simp only [and_true]
  -- the exponent comparison `N^{eH} (charge/ε) N^{aStar eP} / N^{eh0} ≤ N^{ed0 + aStar eP - δ}`
  have key : sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N ≤
      sc (ed0 + aStar * eP - rch_delta) N := by
    have hε : D.ε = coreRadius D.β N := rfl
    rw [hε, rw_charge_eps D.β hN1, rch_sc_prod4 N hN2]
    apply rch_sc_mono N hN1
    have h1 := rch_n1 D.β hβ
    unfold rch_delta at h1 ⊢
    linarith
  have hM' : C * logScale N ^ m * (D.k * sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N) ≤
      C * logScale N ^ m * D.k * sc (ed0 + aStar * eP - rch_delta) N := by
    have hX : D.k * sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N =
        D.k * (sc eH N * (charge N / D.ε) * sc (aStar * eP) N / sc eh0 N) := by ring
    rw [hX, show C * logScale N ^ m * D.k * sc (ed0 + aStar * eP - rch_delta) N =
      C * logScale N ^ m * (D.k * sc (ed0 + aStar * eP - rch_delta) N) by ring]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (pow_nonneg hLpos m))
    exact mul_le_mul_of_nonneg_left key hkpos
  have hsumM : ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j ≤
      C * logScale N ^ m * D.k * sc (ed0 + aStar * eP - rch_delta) N := by
    rw [hmedEq]; exact le_trans hmedM hM'
  have hpos : 0 < sc (eD aStar) N := rch_sc_pos N hN2 _
  -- the groups in reach at `aStar` have a non-omitted member with `A ≥ D_{aStar}`
  have hmem : ∀ a ∈ Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j),
      ∃ k ∈ D.grp a, sc (eD aStar) N ≤ H.A D t k := by
    intro a ha
    have hA := (Finset.mem_filter.1 ha).2.2
    unfold Entries.Amax at hA
    exact (le_sSup_finset_iff (D.grp a) ⟨a, grp_self D a⟩ (fun i => H.A D t i) _).1 hA
  have hkO : ∀ a ∈ Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j),
      ∃ k ∈ D.grp a, k ∉ D.O ∧ sc (eD aStar) N ≤ H.A D t k := by
    intro a ha
    obtain ⟨k, hk, hkA⟩ := hmem a ha
    refine ⟨k, hk, fun hkO => ?_, hkA⟩
    rw [rg_A_omit D H ht hkO] at hkA
    linarith
  let w : Fin N → ℝ := fun k => if D.kind k = .medium then H.A D t k else 0
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    simp only [w]
    split_ifs
    · exact rh_A_nonneg D hD H hH ht k
    · exact le_rfl
  have hdisj : (((Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j)).image
      D.grp : Finset (Finset (Fin N))) : Set (Finset (Fin N))).PairwiseDisjoint id := by
    intro g1 hg1 g2 hg2 hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg1)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg2)
    simp only [Function.onFun, id]
    refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
    have e1 := rh_grp_eq D hx1
    have e2 := rh_grp_eq D hx2
    exact hne (e1.symm.trans e2)
  have hcard : ∀ g ∈ (Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j)).image
      D.grp, g.card ≤ m₀ := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, hk, hkO, -⟩ := hkO a ha
    have hc : (D.grp k).card ≤ m₀ := hR.ref.size k hkO
    rw [rh_grp_eq D hk] at hc
    exact hc
  have hS : ∀ j ∈ Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j),
      ∃ g ∈ (Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j)).image D.grp,
        j ∈ g := fun j hj =>
    ⟨D.grp j, Finset.mem_image_of_mem _ hj, grp_self D j⟩
  have hw : ∀ g ∈ (Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j)).image
      D.grp, ∃ j ∈ g, sc (eD aStar) N ≤ w j := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨k, hk, -, hkA⟩ := hkO a ha
    refine ⟨k, hk, ?_⟩
    have hka : D.kind k = D.kind a := (rh_grp D hD H hk).1
    have hamed : D.kind a = .medium := (Finset.mem_filter.1 ha).2.1
    simp only [w, hka, hamed, ite_true]
    exact hkA
  have hcnt := rch_count _ m₀ hdisj hcard _ hS w hw0 (sc (eD aStar) N) hpos.le hw
  have hsum : ∑ j, w j = ∑ j ∈ Finset.univ.filter (fun j => D.kind j = .medium), H.A D t j := by
    rw [Finset.sum_filter]
  rw [hsum] at hcnt
  have hsplitE : sc (eD aStar) N * sc (-rch_delta) N = sc (ed0 + aStar * eP - rch_delta) N := by
    rw [rch_sc_mul N hN2]; unfold eD; ring_nf
  have hcount : ((Finset.univ.filter (fun j => D.kind j = .medium ∧ sc (eD aStar) N ≤ H.Amax D t j)).card : ℝ) *
      sc (eD aStar) N ≤ m₀ * (C * logScale N ^ m * D.k * (sc (eD aStar) N * sc (-rch_delta) N)) := by
    rw [hsplitE]
    refine le_trans hcnt ?_
    exact mul_le_mul_of_nonneg_left hsumM (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  calc _ ≤ (m₀ : ℝ) * (C * logScale N ^ m * D.k * (sc (eD aStar) N * sc (-rch_delta) N)) := hcount
    _ = ((m₀ : ℝ) * (C * logScale N ^ m * D.k * sc (-rch_delta) N)) * sc (eD aStar) N := by ring

theorem pe_bd (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hM : rch_MixedStmt ζ hζ T pad Cf cf m₀ m₁) (K CR : ℝ) (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∃ Bd : Finset (Finset (Fin N)), (Bd.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
        ∀ j, D.kind j = .primary → sc (eD EStar) N ≤ H.Amax D t j → D.grp j ∉ Bd →
          ((∃ j₂ ∈ D.grp j, rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N ≤
                rch_cr D H t (sc (eD EStar) N) j ∧ rch_cr D H t (sc (eD EStar) N) j ≤ t ∧
              rch_cr D H t (sc (eD EStar) N) j ≤ H.entry D j₂ ∧
              ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧ (2 : ℝ) ^ l * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5 ∧
                sc (eD EStar) N / (C₁ * logScale N) ≤
                  H.shellImpulse D ((2 : ℝ) ^ l * (Uc N false EStar / 2))
                    (rch_cr D H t (sc (eD cStar) N) j + sc (eH + (cStar - EStar) * eP) N)
                    (rch_cr D H t (sc (eD EStar) N) j) j₂)) ∧
          ((∃ j₁ ∈ D.grp j, ∃ l : ℕ, (l : ℝ) ≤ C₁ * logScale N ∧
              (2 : ℝ) ^ l * (Uc N true EStar / 2) ≤ (N : ℝ) ^ 5 ∧
              sc (eD cStar) N / (C₁ * logScale N) ≤
                H.shellImpulse D ((2 : ℝ) ^ l * (Uc N true EStar / 2)) 0
                  (rch_cr D H t (sc (eD cStar) N) j) j₁) ∨
           (∃ j₁ ∈ D.grp j, ∃ u ∈ Ico 0 (rch_cr D H t (sc (eD cStar) N) j), u ≤ H.entry D j₁ ∧
              ∃ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true EStar)) := by
  obtain ⟨C₁, hC₁, C, hC, m, N₀, hT⟩ := rch_tri ζ hζ T pad Cf cf m₀ m₁ hpadpos hM K CR hK hCR
  have hδ : (0 : ℝ) < rch_delta := by unfold rch_delta; norm_num
  obtain ⟨CL, hCL, hLog⟩ := pe_logpow_le m hδ
  obtain ⟨N₁, hN₁⟩ := pe_absorb (C * CL) (a := rch_delta / 2) (b := rch_delta / 4) (by linarith)
  have hIE : ∀ N : ℕ, IsLevel N EStar := fun N =>
    ⟨⟨by unfold EStar; norm_num, le_rfl⟩, Or.inl (by simp)⟩
  have hcgE : cStar ≤ EStar := by unfold cStar EStar; norm_num
  refine ⟨C₁, hC₁, rch_delta / 4, by linarith, m, max N₀ N₁, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN₁' : N₁ ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨Bd, hcard, halt⟩ := hT f N hN₀ hN2 D hζD hR H hH n t hP EStar (hIE N) hcgE
  refine ⟨Bd, ?_, halt⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  have hDE : 0 < sc (eD EStar) N := rch_sc_pos N hN2 _
  have hkpos : 0 ≤ D.k := le_trans (by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
    hR.k_low
  have hLnn : 0 ≤ logScale N := rw_logScale_nonneg hN1
  have hP0 : 0 ≤ sc (-rch_delta) N := Real.rpow_nonneg hN0.le _
  have hsplit : sc (ed0 + 2 * cStar * eP) N ≤ sc (eD EStar) N * sc (-rch_delta) N := by
    rw [rch_sc_mul N hN2]
    apply rch_sc_mono N hN1
    have h9 := rch_n9c
    unfold eD
    unfold rch_delta at h9 ⊢
    linarith
  have h2 : C * logScale N ^ m * D.k * sc (ed0 + 2 * cStar * eP) N ≤
      C * logScale N ^ m * D.k * (sc (eD EStar) N * sc (-rch_delta) N) :=
    mul_le_mul_of_nonneg_left hsplit (mul_nonneg (mul_nonneg hC.le (pow_nonneg hLnn m)) hkpos)
  have hcard2 : (Bd.card : ℝ) * sc (eD EStar) N ≤ (C * logScale N ^ m * D.k * sc (-rch_delta) N) * sc (eD EStar) N := by
    have e : C * logScale N ^ m * D.k * (sc (eD EStar) N * sc (-rch_delta) N) =
        (C * logScale N ^ m * D.k * sc (-rch_delta) N) * sc (eD EStar) N := by ring
    linarith [hcard, h2, e]
  have hcard3 : (Bd.card : ℝ) ≤ C * logScale N ^ m * D.k * sc (-rch_delta) N :=
    le_of_mul_le_mul_right hcard2 hDE
  have hLm : logScale N ^ m ≤ CL * (N : ℝ) ^ (rch_delta / 2) := hLog N hN2
  have hPQ : sc (-rch_delta) N * (N : ℝ) ^ (rch_delta / 2) = (N : ℝ) ^ (-(rch_delta / 2)) := by
    unfold sc; rw [← Real.rpow_add hN0]; congr 1; ring
  have hw : 0 ≤ C * D.k * sc (-rch_delta) N := mul_nonneg (mul_nonneg hC.le hkpos) hP0
  have hfin1 : (Bd.card : ℝ) ≤ C * CL * D.k * (N : ℝ) ^ (-(rch_delta / 2)) := by
    calc (Bd.card : ℝ) ≤ C * logScale N ^ m * D.k * sc (-rch_delta) N := hcard3
      _ = logScale N ^ m * (C * D.k * sc (-rch_delta) N) := by ring
      _ ≤ (CL * (N : ℝ) ^ (rch_delta / 2)) * (C * D.k * sc (-rch_delta) N) :=
          mul_le_mul_of_nonneg_right hLm hw
      _ = C * CL * D.k * (sc (-rch_delta) N * (N : ℝ) ^ (rch_delta / 2)) := by ring
      _ = C * CL * D.k * (N : ℝ) ^ (-(rch_delta / 2)) := by rw [hPQ]
  have hfin2 : C * CL * (N : ℝ) ^ (-(rch_delta / 2)) ≤ (N : ℝ) ^ (-(rch_delta / 4)) :=
    hN₁ N hN₁' hN2
  calc (Bd.card : ℝ) ≤ C * CL * D.k * (N : ℝ) ^ (-(rch_delta / 2)) := hfin1
    _ = D.k * ((C * CL) * (N : ℝ) ^ (-(rch_delta / 2))) := by ring
    _ ≤ D.k * (N : ℝ) ^ (-(rch_delta / 4)) := mul_le_mul_of_nonneg_left hfin2 hkpos
    _ = (N : ℝ) ^ (-(rch_delta / 4)) * D.k := by ring

end ChaosF.Proofs
