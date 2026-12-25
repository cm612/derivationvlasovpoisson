module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TrjLgA1
public import ChaosF.Final.Proofs.TrjLgA2
public import ChaosF.Final.Proofs.TrjNum
public import ChaosF.Section4.Proofs.TrpMean
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section4.Proofs.PrcCovC

/-! # Part F, `trj_large`: the probabilistic input (brief item (1); prefix `lga_`)

`lga_time` gives, for every grid time `t ∈ [0,T]`, one event of confidence `a` (for the product law at
`t`) on which all velocities are at most `C₁ p` and, for every dyadic radius `ρ_k = 2^k N^{-1/2}`,
`k ≤ N`, the weighted pair count at radius `3ρ_k` is at most `C₂ N² ρ_k³`.

Proof: one event per scale from `trp_mean` (confidence `a+3`) with the kernel `lgaK`, the error terms
from `lga_err`, the speed event from `speed_tail_proof` (confidence `a+3`), and the union bound over the
`N+2` events, using `prc_exp_poly`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

lemma lga_sg_meas {N : ℕ} {a C : ℝ} {μ : Measure (Config N)} {G : Set (Config N)}
    (h : SampleGood a C μ G) : MeasurableSet G := h.1

lemma lga_sg_bd {N : ℕ} {a C : ℝ} {μ : Measure (Config N)} {G : Set (Config N)}
    (h : SampleGood a C μ G) : μ Gᶜ ≤ ENNReal.ofReal (C * Real.exp (-a * likelihoodScale N)) := h.2

theorem lga_time (T pad Cf cf a : ℝ) (ha : 0 < a) (hT : 0 < T) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t : ℝ, ∃ G : Set (Config N), t ∈ Icc 0 T →
        SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
          (∀ i : Fin N, 1 + ‖(Z i).2‖ ≤ C₁ * likelihoodScale N) ∧
          ∀ k : ℕ, k ≤ N → ∑ i, ∑ j ∈ univ.erase i,
            (if ‖(Z i).1 - (Z j).1‖ ≤ 3 * ((2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ))) then (1 + ‖(Z j).2‖) else 0) ≤
              C₂ * (N : ℝ) ^ 2 * ((2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
  by_cases hpos : 0 < Cf ∧ 0 < cf
  swap
  · exact ⟨1, one_pos, 1, one_pos, 2, fun f hf => (hpos ⟨hf.C_pos, hf.c_pos⟩).elim⟩
  obtain ⟨hCf, hcf⟩ := hpos
  obtain ⟨Cs, hCs, Ns, hspeed⟩ := speed_tail_proof T pad Cf cf (a + 3) (by linarith)
  obtain ⟨Ct, hCt, hTrp⟩ := trp_mean (a + 3) (by linarith)
  obtain ⟨Nl, hNl⟩ := Filter.eventually_atTop.1 (trj_log_pow 2)
  obtain ⟨Ne, hNe⟩ := prc_exp_poly 1
  obtain ⟨C₂, hC₂, hErr⟩ := lga_err Ct (Cs + 3) (lgaDm Cf cf + 1) (lgaDb Cf cf) hCt.le (by linarith)
    (by linarith [lga_Dm_nonneg (cf := cf) hCf.le]) (lga_Db_nonneg (cf := cf) hCf.le hcf)
  refine ⟨Cs + 3, by linarith, C₂, hC₂, max (max 2 Ns) (max Nl Ne), ?_⟩
  intro f hf N hN hN2 t
  by_cases ht : t ∈ Icc 0 T
  swap
  · exact ⟨∅, fun h => absurd h ht⟩
  have hNs : Ns ≤ N := (le_trans (le_max_right 2 Ns) (le_max_left _ _)).trans hN
  have hNl' : Nl ≤ N := (le_trans (le_max_left Nl Ne) (le_max_right _ _)).trans hN
  have hNe' : Ne ≤ N := (le_trans (le_max_right Nl Ne) (le_max_right _ _)).trans hN
  have hN2' : (2 : ℕ) ≤ N := (le_trans (le_max_left 2 Ns) (le_max_left _ _)).trans hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have htW : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t htW).1
  have hprod : productLaw f t N = Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) :=
    (RepulsiveChaos.markLaw_facts hf.toRepulsive t htW).2 N
  set p := likelihoodScale N with hp
  have hp1 : 1 ≤ p := by
    rw [hp]; unfold likelihoodScale eta; exact Real.one_le_rpow hNR (by norm_num)
  have hp0 : 0 ≤ p := by linarith
  -- the speed event
  have hGs := hspeed f hf N hNs hN2' t ht
  obtain ⟨Gs, hGs1, hGsb⟩ := hGs
  -- the scale events
  have hscale : ∀ k : ℕ, ∃ G : Set (Config N), SampleGood (a + 3) 1 (productLaw f t N) G ∧
      ∀ Z ∈ G, |∑ i, ∑ j ∈ univ.erase i, lgaK ((2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)))
        ((Cs + 3) * p) (Z i) (Z j)| ≤
        C₂ * (N : ℝ) ^ 2 * ((2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := by
    intro k
    set ρ : ℝ := (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) with hρdef
    have hsN : Real.sqrt N * (N : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]
      norm_num
    have hρpos : 0 < ρ := by
      rw [hρdef]; exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
    have hρs : 1 ≤ ρ * Real.sqrt N := by
      have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have : ρ * Real.sqrt N = (2 : ℝ) ^ k := by
        rw [hρdef]; linear_combination (2 : ℝ) ^ k * hsN
      rw [this]; exact hk
    have hBpos : 0 < (Cs + 3) * p := mul_pos (by linarith) (by linarith)
    obtain ⟨hr, hc, hm⟩ := lga_kernel hf htW hρpos hBpos
    have h0 : 0 ≤ (Cs + 3) * p * ρ ^ 3 := mul_nonneg (mul_nonneg (by linarith) hp0) (pow_nonneg hρpos.le 3)
    have hMle : lgaDm Cf cf * ((Cs + 3) * p) * ρ ^ 3 ≤ (lgaDm Cf cf + 1) * ((Cs + 3) * p) * ρ ^ 3 := by
      linarith
    have hpk := hTrp N hN2' (RepulsiveChaos.markLaw f t) (lgaK ρ ((Cs + 3) * p)) (lga_K_meas ρ _)
      ((Cs + 3) * p) ((lgaDm Cf cf + 1) * ((Cs + 3) * p) * ρ ^ 3) (lgaDb Cf cf * ρ ^ 3) hBpos
      (mul_pos (mul_pos (by linarith [lga_Dm_nonneg (cf := cf) hCf.le]) hBpos) (pow_pos hρpos 3))
      (fun z z' => (lga_abs_le ρ _ hBpos z z').1)
      (fun z => (hr z).trans hMle) (fun z' => (hc z').trans hMle) hm
    obtain ⟨G, hG1, hG2⟩ := hpk
    refine ⟨G, ?_, fun Z hZ => ?_⟩
    · rw [hprod]; exact hG1
    · have h1 := hG2 Z hZ
      have h2 := hErr N hN2' ρ ((Cs + 3) * p) ((lgaDm Cf cf + 1) * ((Cs + 3) * p) * ρ ^ 3)
        (lgaDb Cf cf * ρ ^ 3) hρs rfl rfl rfl
      exact h1.trans h2
  choose Gk hGk using hscale
  have hbound : ∀ Z ∈ Gs ∩ ⋂ k : Fin (N + 1), Gk (k : ℕ), ∀ i : Fin N, 1 + ‖(Z i).2‖ ≤ (Cs + 3) * p := by
    intro Z hZ i
    have hspd := hGsb Z hZ.1
    have h3 : (Cs + 3) * p = Cs * p + 3 * p := by ring
    have h4 : 0 ≤ 3 * p := by linarith
    have h5 : 0 ≤ Cs * p := mul_nonneg hCs.le hp0
    by_cases h : logScale N ^ 2 < ‖(Z i).2‖
    · have hmem : i ∈ univ.filter (fun i => logScale N ^ 2 < ‖(Z i).2‖) := mem_filter.2 ⟨mem_univ _, h⟩
      have hle := Finset.single_le_sum (f := fun i => 1 + ‖(Z i).2‖) (fun j _ => by positivity) hmem
      linarith
    · push_neg at h
      have hlog := hNl N hNl'
      have hLS : logScale N = Real.log (2 * (N : ℝ)) := rfl
      have hq : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ p := by
        rw [hp]; unfold likelihoodScale eta
        exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)
      have hq1 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hNR (by norm_num)
      have hv : ‖(Z i).2‖ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [hLS] at h; exact h.trans hlog
      linarith
  have hX0 : 0 ≤ Real.exp (-(a + 3) * p) := (Real.exp_pos _).le
  have hNe'' : (N : ℝ) ≤ Real.exp p := by
    have h := hNe N hNe' hN2'
    rw [pow_one, ← hp] at h
    exact h
  have he : Real.exp p * Real.exp (-(a + 3) * p) = Real.exp (-(2 * p)) * Real.exp (-a * p) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 : 3 * Real.exp (-(2 * p)) ≤ 1 := by
    have h3' : 3 ≤ Real.exp (2 * p) := by linarith [Real.add_one_le_exp (2 * p)]
    have hp1' : Real.exp (-(2 * p)) * Real.exp (2 * p) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h3' (Real.exp_pos (-(2 * p))).le
    linarith
  have hreal : ((N : ℝ) + 2) * (1 * Real.exp (-(a + 3) * p)) ≤ 1 * Real.exp (-a * p) := by
    rw [one_mul, one_mul]
    have s1 : ((N : ℝ) + 2) * Real.exp (-(a + 3) * p) ≤ 3 * N * Real.exp (-(a + 3) * p) :=
      mul_le_mul_of_nonneg_right (by linarith) hX0
    have s2 : (N : ℝ) * Real.exp (-(a + 3) * p) ≤ Real.exp p * Real.exp (-(a + 3) * p) :=
      mul_le_mul_of_nonneg_right hNe'' hX0
    have s4 : (3 * Real.exp (-(2 * p))) * Real.exp (-a * p) ≤ 1 * Real.exp (-a * p) := by
      exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    linarith
  set Gall := Gs ∩ ⋂ k : Fin (N + 1), Gk (k : ℕ) with hGall
  have hmeas : MeasurableSet Gall :=
    (lga_sg_meas hGs1).inter (MeasurableSet.iInter fun k => lga_sg_meas (hGk k).1)
  have hsub : Gallᶜ ⊆ Gsᶜ ∪ ⋃ k : Fin (N + 1), (Gk (k : ℕ))ᶜ := by
    intro Z hZ
    by_cases h1 : Z ∈ Gs
    · right
      simp only [mem_iUnion, mem_compl_iff]
      by_contra hc
      push_neg at hc
      exact hZ ⟨h1, mem_iInter.2 fun k => hc k⟩
    · left; exact h1
  have hmeasμ : (productLaw f t N) Gallᶜ ≤ ENNReal.ofReal (1 * Real.exp (-a * p)) := by
    calc (productLaw f t N) Gallᶜ ≤ (productLaw f t N) (Gsᶜ ∪ ⋃ k : Fin (N + 1), (Gk (k : ℕ))ᶜ) :=
          measure_mono hsub
      _ ≤ (productLaw f t N) Gsᶜ + (productLaw f t N) (⋃ k : Fin (N + 1), (Gk (k : ℕ))ᶜ) :=
          measure_union_le _ _
      _ ≤ (productLaw f t N) Gsᶜ + ∑ k : Fin (N + 1), (productLaw f t N) (Gk (k : ℕ))ᶜ :=
          add_le_add le_rfl (measure_iUnion_fintype_le _ _)
      _ ≤ ENNReal.ofReal (1 * Real.exp (-(a + 3) * p)) +
            ∑ k : Fin (N + 1), ENNReal.ofReal (1 * Real.exp (-(a + 3) * p)) :=
          add_le_add (lga_sg_bd hGs1) (Finset.sum_le_sum fun k _ => lga_sg_bd (hGk k).1)
      _ = ENNReal.ofReal (((N : ℝ) + 2) * (1 * Real.exp (-(a + 3) * p))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (p := ((N + 1 : ℕ) : ℝ)) (by positivity),
            ← ENNReal.ofReal_add (p := 1 * Real.exp (-(a + 3) * p))
              (q := ((N + 1 : ℕ) : ℝ) * (1 * Real.exp (-(a + 3) * p))) (by positivity) (by positivity)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (1 * Real.exp (-a * p)) := ENNReal.ofReal_le_ofReal hreal
  refine ⟨Gall, fun _ => ?_⟩
  refine ⟨?_, fun Z hZ => ⟨hbound Z hZ, fun k hk => ?_⟩⟩
  · unfold SampleGood
    exact ⟨hmeas, hmeasμ⟩
  · have hkb : Z ∈ Gk (k : ℕ) := mem_iInter.1 hZ.2 ⟨k, Nat.lt_succ_of_le hk⟩
    have hEq : ∑ i, ∑ j ∈ univ.erase i,
        (if ‖(Z i).1 - (Z j).1‖ ≤ 3 * ((2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ))) then (1 + ‖(Z j).2‖) else 0) =
        ∑ i, ∑ j ∈ univ.erase i, lgaK ((2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ))) ((Cs + 3) * p) (Z i) (Z j) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold lgaK
      split_ifs with h
      · exact (min_eq_left (hbound Z hZ j)).symm
      · rfl
    rw [hEq]
    exact (le_abs_self _).trans ((hGk k).2 Z hkb)

end ChaosF.Proofs
