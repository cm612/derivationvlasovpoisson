module

public import ChaosF.Section9.Proofs.OmiRegularSplit
public import ChaosF.Section9.Proofs.OmiRegularCross
public import ChaosF.Section9.Proofs.OmiCrossCost

/-! # Unweighted and weighted crossing work on a subinterval of an old block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set MeasureTheory Classical

private lemma omi_regular_block_raw {N : ℕ} (hN : 2 ≤ N) {D : Block N} {H : Entries N}
    {f : ℝ → Phase → ℝ} {C c : ℝ} (hC : 0 < C) {m : ℕ} (hr : H.RegularBounds D f C c m)
    (i : Fin N) {a b : ℝ} (ha : a ∈ Icc 0 D.tf) (hb : b ∈ Icc a D.tf)
    (he : b ≤ H.entry D i) (hlen : b-a ≤ scH N) :
    (∫ u in a..b, ∑ j ∈ H.partners D u i, D.F u i j) ≤
      C * logScale N ^ m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N) := by
  have hn : 1 ≤ N := by omega
  have hUm := rs_sc_pos eUm N hn
  have hehs := rs_sc_pos ehs N hn
  have hhi : sc ehs N ≤ H.hi D b i := le_max_left _ _
  have hspeed : sc eUm N ≤ sc (if D.kind i = .primary then eU else eUm) N := by
    split_ifs
    · exact rg_sc_le (by norm_num [eUm, lStar, eP, eta]) N hn
    · exact le_rfl
  have hrecip := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hUm hspeed
  have htime : (b-a) / H.hi D b i ≤ scH N / sc ehs N :=
    (div_le_div_of_nonneg_right hlen (hehs.trans_le hhi).le).trans
      (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg N) _) hehs hhi)
  have hL : 0 ≤ logScale N := zero_le_one.trans (ro_logScale_ge hN)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hε := block_eps_pos D hN
  have hcoef : 0 ≤ C * logScale N ^ m * (charge N / D.ε) := by positivity
  have hcross := (hr.cross i a ha b hb he).1
  rw [Entries.crossI] at hcross
  exact hcross.trans (mul_le_mul_of_nonneg_left (add_le_add hrecip htime) hcoef)

theorem omi_regular_block (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N ≥ N₀, 2≤N → ∀ Z : ℝ → Config N, ∀ te : ℝ, ∀ R : Run N,
      R.Valid E Z te pad Cf cf r → ∀ l<nSteps (blockLen T N) te,
      let D := R.block E Z te l
      let H := R.H l
      let U := R.U E Z te l
      ∀ Y ⊆ Uᶜ, ∀ a b : ℝ, 0≤a → a≤b → b≤D.tf → b-a≤scH N →
        let δ := H.displacedImpulse D b - H.displacedImpulse D a
        let F := fun u i => Finset.univ.filter (fun j => j∉U ∧ j∉D.grp i ∧ D.r u i j < S9.dm N)
        (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ F u i, D.F u i j) ≤
          Y.card * (r.C * logScale N ^ r.m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N)) + δ ∧
        (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ F u i, D.F u i j * min 1 (D.r u i j+D.w u i j)) ≤
          Y.card * (C * logScale N ^ 4 * (charge N/D.ε) * (1+scH N/sc ehs N)) + δ := by
  by_cases hp : 0 < pad
  · obtain ⟨C, hC, Nc, hcross⟩ := omi_regular_cross T pad Cf cf r.m₀ r.CR
      (zero_lt_one.trans_le hr.1) r.K hr.2.1
    obtain ⟨Np, hp'⟩ := vp_sc_small (pad/2) (by positivity)
    refine ⟨C, hC, max Nc Np, ?_⟩
    intro E hE hT N hn hN Z te R hR l hl
    let D := R.block E Z te l
    let H := R.H l
    dsimp only
    intro Y hy a b ha hab hb hlen
    have hl' : l < nSteps (blockLen E.T N) te := by rwa [hT]
    obtain ⟨hReady, hh, _, _, hreg⟩ := hR l hl'
    have hDT : D.Physical T pad E.f := hT ▸ hReady.physical
    have hf : ChaosData T pad Cf cf E.f := hT ▸ hE.data
    have htf : D.tf < pad := by
      have h := omi_block_tf hReady.data.T_pos hN te l
      have hs := hp' N ((le_max_right _ _).trans hn)
      have heH : scBigH N = sc eH N := by
        unfold scBigH powScale sc eH
        congr 1
        norm_num
      rw [← heH] at hs
      exact h.trans_lt (hs.trans_lt (by linarith only [hp]))
    have hY (i : Fin N) (hi : i ∈ Y) : i ∉ H.before D H.len := Finset.mem_compl.mp (hy hi)
    have hO (i : Fin N) (hi : i ∈ Y) : i ∉ D.O := fun h => hY i hi (Finset.mem_union_left _ h)
    have hent (i : Fin N) (hi : i ∈ Y) : b ≤ H.entry D i := by
      have hcur : i ∉ H.cur D b := by
        intro h
        apply hY i hi
        simp only [Entries.cur, Entries.before, min_self, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_range] at h ⊢
        exact h.elim Or.inl (fun ⟨j, hj, hij⟩ => Or.inr ⟨j, hj.1, hij⟩)
      exact ((rg_notmem_cur_iff D H i hb).mp hcur).2.le
    have hraw := omi_regular_split_partners_int hN D hDT H hh Y hy ha hab hb
      (fun _ _ _ => 1) (fun _ _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ => continuousOn_const)
    have hweight := omi_regular_split_partners_int hN D hDT H hh Y hy ha hab hb
      (fun u i j => min 1 (D.r u i j + D.w u i j))
      (fun u i j => ⟨le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _)), min_le_left _ _⟩)
      (fun i j => continuousOn_const.inf (((phys_gamma D hDT i).sub (phys_gamma D hDT j)).norm.add
        ((phys_vel D hDT i).sub (phys_vel D hDT j)).norm))
    have h₁ (i : Fin N) (hi : i ∈ Y) := omi_regular_block_raw hN hr.2.2.1 hreg i
      ⟨ha, hab.trans hb⟩ ⟨hab, hb⟩ (hent i hi) hlen
    have h₂ (i : Fin N) (hi : i ∈ Y) :
        (∫ u in a..b, ∑ j ∈ H.partners D u i, D.F u i j * min 1 (D.r u i j+D.w u i j)) ≤
          C * logScale N ^ 4 * (charge N/D.ε) * (1+scH N/sc ehs N) := by
      have h := hcross E.f hf N ((le_max_left _ _).trans hn) D hDT htf hReady.m₀_eq
        hReady.ref H hh i (hO i hi) a b ⟨ha, hab.trans hb⟩ ⟨hab, hb⟩ (hent i hi)
        (omi_regular_cross_hyp hreg hb)
      have hq : 0 ≤ charge N := by unfold charge; positivity
      have he := block_eps_pos D hN
      have hL : 0 ≤ logScale N := zero_le_one.trans (ro_logScale_ge hN)
      have hc₀ : 0 ≤ C * logScale N ^ 4 * (charge N/D.ε) := by positivity
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (div_le_div_of_nonneg_right hlen (rs_sc_pos ehs N (by omega)).le) 1) hc₀)
    simp only [mul_one] at hraw
    refine ⟨hraw.trans (add_le_add ?_ le_rfl), hweight.trans (add_le_add ?_ le_rfl)⟩
    · exact (Finset.sum_le_sum h₁).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    · exact (Finset.sum_le_sum h₂).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  · refine ⟨1, by norm_num, 0, ?_⟩
    intro E hE
    exact False.elim (hp hE.data.pad_pos)

end ChaosF.Proofs
