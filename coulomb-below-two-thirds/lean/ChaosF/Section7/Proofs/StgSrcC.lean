module

public import ChaosF.Section7.Proofs.TutTest
public import ChaosF.Section7.Proofs.StgSrcB

/-! # Source clause, part C: the count of blocked-free tuples with the abstract tail (prefix `sts_`)

`sts_fixed`: the per-family mass bound of `arr_probe_disjoint` (its internal proof) in product form, without the factorial.
`sts_count` (U1): the additive form of `tut_count`, via `sts_tail` (T1) in place of `arr_probe_count`.
-/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

/-- The per-family mass bound (internal to `arr_probe_disjoint`), product form. -/
theorem sts_fixed (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ Q Q' : (Fin (n + 2) → Phase) → Prop, MeasurableSet {w | Q' w} → (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w → Q' (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ m : ℝ, 0 ≤ m → (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          {w | Q' w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧ ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
            ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal m →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∃ q : ℝ≥0∞, (N : ℝ≥0∞) ^ (n + 2) * q ≤ ENNReal.ofReal m ∧
        ∀ k : ℕ, ∀ M : Fin k → Fin (n + 2) → Fin N, Function.Injective (Function.uncurry M) →
          productLaw F.E.f (L.I.from' back) N (⋂ e, {Y : Config N | Fine F L back Y (ypos F L back Y) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧ Q fun r => Y (M e r)}) ≤
            (ENNReal.ofReal (C * (z / scRf N) ^ 2) * q) ^ k := by
  obtain ⟨C,hC,hlift⟩ := arr_probe_lift
  obtain ⟨K,hK,hdens⟩ := arr_probe_density P Bs T pad Cf cf
  obtain ⟨N₁,h₁⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₂,h₂⟩ := arr_probe_window P Bs T pad Cf cf
  let D := 202 * (4 * (4 + κ)) ^ 3
  have hD : 0 < D := by unfold D; positivity
  refine ⟨K*C*D, by positivity, N₁ + N₂ + 2, ?_⟩
  intro F N L back hN h _ hab _ hT Q Q' hQ hQQ' m hm hmean z hz
  let s := L.I.from' back
  let b := L.I.b
  have hb : s ≤ b := by
    cases back
    · exact hab
    · exact le_rfl
  obtain ⟨hexp,hsmall,hκρ,hd,hs,hr⟩ := h₁ N (by omega) (by omega)
  obtain ⟨hpad,hρ,hε⟩ := h₂ F N s (by omega) h
  obtain ⟨hg,hcomp,hμ,hprob⟩ := hdens F N s h
  let ν := RepulsiveChaos.markLaw F.E.f s
  let _ : IsProbabilityMeasure ν := hprob
  let μ := Measure.pi (fun _ : Fin N => ν)
  let E := arr_probe_coarse N F s b L.T' Q'
  have hE : MeasurableSet E := arr_probe_coarse_meas s P Bs T pad Cf cf h hpad b L.T' Q' hQ
  let W := fun p : Fin (n + 2) → Fin N => {Y : Config N |
    Fine F L back Y (ypos F L back Y) κ z (Icc b L.T') (p 0) (p 1) ∧ Q fun r => Y (p r)}
  refine ⟨(Measure.pi fun _ : Fin (n + 2) => ν) E, hmean, fun k M hM => ?_⟩
  let j : Fin k ↪ Fin N := ⟨fun e => M e 1, by
    intro u v huv
    have huv' : (u,(1 : Fin (n + 2))) = (v,1) := hM huv
    exact congrArg Prod.fst huv'⟩
  let A := {Y : Config N | ∀ e, Y ∈ arr_probe_fine F s b L.T' κ z (M e 1) (M e 0)}
  let B := {Y : Config N | ∀ e, (fun r => Y (M e r)) ∈ E}
  have hA : MeasurableSet A := by
    unfold A
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      arr_probe_fine_meas s P Bs T pad Cf cf h b L.T' (κ*z) hb hT (M e 1) (M e 0)
  have hB : MeasurableSet B := by
    unfold B
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      hE.preimage (measurable_pi_iff.mpr fun r => measurable_pi_apply (M e r))
  have hWA : (⋂ e, W (M e)) ⊆ A := by
    intro Y hY e
    exact arr_probe_reverse F s b L.T' κ z (M e 0) (M e 1) (mem_iInter.mp hY e).1.2
  have hWB : ∀ Y ∈ ⋂ e, W (M e), ∀ ξ : Fin N → Pos, (∀ i ∈ Finset.univ.image j, ‖ξ i‖ ≤ 1) →
      Y + arrShift (Finset.univ.image j) (scRf N) ξ ∈ B := by
    intro Y hY ξ hξ e
    have he := mem_iInter.mp hY e
    apply arr_probe_shift_fine s P Bs T pad Cf cf h hexp hs hr hb hT hz.2 hκ hκρ Y _ ξ hξ
      (M e) he.1.2 Q'
    rw [arr_probe_tuple M hM j (fun _ => rfl)]
    exact hQQ' _ _ ((hξ _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)).trans
      (by norm_num)) he.2
  have hν : μ B = ((Measure.pi fun _ : Fin (n + 2) => ν) E)^k := arr_coarse_family ν E hE M hM
  rw [mul_pow, ← hν, ← ENNReal.ofReal_pow (by positivity : 0 ≤ K*C*D*(z/scRf N)^2),
    mul_assoc (K*C) D]
  refine hlift j (scRf N) _ hg K hK hcomp μ hμ _ A B hA hB hWA hWB _ (by positivity) ?_
  intro Y hY
  apply arr_probe_fine_grid s Y _ (arr_probe_matching M hM) j (fun _ => rfl)
    P Bs T pad Cf cf h hexp hsmall hb hT (hε.trans_le hz.1) hz.2 (hz.2.trans hρ) hκ hκρ hd hs hr
  intro e
  change scBf N / 4 ≤ ‖(F.rel s Y (M e 1) (M e 0) F.α).2‖
  rw [Pred.rel, Prod.snd_sub, norm_sub_rev]
  exact (hY e).2.1

/-- The bad event of one class `e`, scale `z`, degree `D`: a family of tuples with conflict degree `≤ D`,
at least `e m + k D` members. -/
def sts_bad (F : Pred) {N : ℕ} (L : Restart N) (back : Bool) (κ : ℝ) (n : ℕ) (Q : (Fin (n + 2) → Phase) → Prop)
    (m : ℝ) (k : ℕ) (D : ℝ) (z : ℝ) : Set (Config N) :=
  {Z | ∃ 𝒮 : Finset (Fin (n + 2) → Fin N), (∀ τ ∈ 𝒮, Function.Injective τ ∧
      Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q fun r => Z (τ r)) ∧
    (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℝ) ≤ D) ∧ Real.exp 1 * m + k * D ≤ (𝒮.card : ℝ)}

/-- **U1, additive count** (`sts_count`): the families of tuples of one class, with conflict degree `≤ D`, have at most
`C ((z/R)^2 M + p (D+1))` members on a good event, for all `D` simultaneously. -/
theorem sts_count (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 0 < κ) (n : ℕ) (a : ℝ) (ha : 0 < a) (q₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
          ∀ Z ∈ G, ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin (n + 2) → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q e fun r => Z (τ r)) →
            ∀ D : ℕ, (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℕ) ≤ D) →
              (𝒮.card : ℝ) ≤ C * ((z / scRf N) ^ 2 * M e + likelihoodScale N * (D + 1)) := by
  obtain ⟨C₀, hC₀, N₀, hfix⟩ := sts_fixed P hP Bs T pad Cf cf κ hκ n
  have hq0 : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = a + 10 * (q₀ : ℝ) + 10 * n + 38 := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hAdef]; have := abs_nonneg a; linarith [le_abs_self a]
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hCpos : 0 < Real.exp 1 * C₀ + Real.exp 1 + A + 1 := by
    have := mul_pos hexp1 hC₀; linarith
  refine ⟨Real.exp 1 * C₀ + Real.exp 1 + A + 1, hCpos, N₀ + 1, ?_⟩
  intro F N L back hN hS ha1 hab hbT hTθ ι _ hι Q Q' M hQ
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hlogp, hp1⟩ := tut_log_le_p N hN1
  have hratio := tut_ratio_le F.E.β hS.env.beta N hN1
  have hερ : F.E.ε N ≤ scRho N := hratio.2.1
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hcardU : Fintype.card (Fin (n + 2) → Fin N) = N ^ (n + 2) := by simp
  -- the single-class, single-degree bound
  have hbad_le : ∀ e, ∀ z ∈ shells F.E N, ∀ D : ℕ,
      productLaw F.E.f (L.I.from' back) N (sts_bad F L back κ n (Q e)
        (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) ⌈A * likelihoodScale N⌉₊ (D : ℝ) z)
        ≤ ENNReal.ofReal (Real.exp (-(A * likelihoodScale N))) := by
    intro e z hz D
    have hm : 0 ≤ M e := (hQ e).2.2.1
    have hzI := tut_shell_mem F.E N z hz hερ
    have hx0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) hm
    obtain ⟨q, hq, hfq⟩ := hfix F N L back (by omega) hS ha1 hab hbT hTθ (Q e) (Q' e) (hQ e).1 (hQ e).2.1
      (M e) hm (hQ e).2.2.2 z hzI
    have hmean : (N : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * q) ≤
        ENNReal.ofReal (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) := by
      calc (N : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * q)
          = ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * ((N : ℝ≥0∞) ^ (n + 2) * q) := by ring
        _ ≤ ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * ENNReal.ofReal (M e) :=
          by gcongr
        _ = ENNReal.ofReal (C₀ * ((z / scRf N) ^ 2 * M e)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₀.le (sq_nonneg _)), mul_assoc]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    have hst := sts_tail (k := ⌈A * likelihoodScale N⌉₊) (productLaw F.E.f (L.I.from' back) N)
      (fun τ => {Y : Config N | Fine F L back Y (ypos F L back Y) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q e fun r => Y (τ r)})
      (ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * q) (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) (D : ℝ)
      (by linarith [mul_nonneg hC₀.le hx0]) (Nat.cast_nonneg D) hmean
      (fun M' hM' => hfq _ M' hM')
    have hle : Real.exp (-((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ)) ≤ Real.exp (-(A * likelihoodScale N)) := by
      apply Real.exp_le_exp.2
      have := Nat.le_ceil (A * likelihoodScale N)
      linarith
    exact hst.trans (ENNReal.ofReal_le_ofReal hle)
  -- the union over classes, shells and degrees `D ∈ range (N^(n+2)+1)`
  let B : Set (Config N) := ⋃ e ∈ (Finset.univ : Finset ι), ⋃ z ∈ shells F.E N,
    ⋃ D ∈ Finset.range (N ^ (n + 2) + 1), sts_bad F L back κ n (Q e)
      (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) ⌈A * likelihoodScale N⌉₊ (D : ℝ) z
  have hBle : productLaw F.E.f (L.I.from' back) N B ≤ ENNReal.ofReal (∑ e ∈ (Finset.univ : Finset ι),
      ∑ z ∈ shells F.E N, ∑ D ∈ Finset.range (N ^ (n + 2) + 1), Real.exp (-(A * likelihoodScale N))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun z _ =>
      Finset.sum_nonneg fun D _ => (Real.exp_pos _).le)]
    refine Finset.sum_le_sum fun e _ => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => Finset.sum_nonneg fun D _ => (Real.exp_pos _).le)]
    refine Finset.sum_le_sum fun z hz => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun D _ => (Real.exp_pos _).le)]
    exact Finset.sum_le_sum fun D _ => hbad_le e z hz D
  have hsum_real : ∑ e ∈ (Finset.univ : Finset ι), ∑ z ∈ shells F.E N, ∑ D ∈ Finset.range (N ^ (n + 2) + 1),
      Real.exp (-(A * likelihoodScale N))
      = (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) * (((N : ℝ) ^ (n + 2) + 1) * Real.exp (-(A * likelihoodScale N)))) := by
    simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  -- the arithmetic of the union bound
  have eN : ∀ m : ℕ, (N : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log N) := fun m => by
    rw [Real.exp_natCast_mul, Real.exp_log hNpos]
  have hcard_ι : (Fintype.card ι : ℝ) ≤ Real.exp ((q₀ : ℝ) * (10 * likelihoodScale N)) := by
    refine hι.trans ?_
    rw [eN q₀]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlogp hq0)
  have hcard_sh : ((shells F.E N).card : ℝ) ≤ Real.exp (17 * likelihoodScale N) := by
    have := tut_shells_card_le F.E N hN1 hS.env.beta
    linarith [Real.add_one_le_exp (17 * likelihoodScale N)]
  have hrange : (N : ℝ) ^ (n + 2) + 1 ≤ Real.exp (likelihoodScale N) *
      Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) := by
    have h1 : (N : ℝ) ^ (n + 2) ≤ Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) := by
      rw [eN]
      apply Real.exp_le_exp.2
      push_cast
      exact mul_le_mul_of_nonneg_left hlogp (by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (n + 2) := one_le_pow₀ (by exact_mod_cast hN1)
    have h3 : (2 : ℝ) ≤ Real.exp (likelihoodScale N) := by
      linarith [Real.add_one_le_exp (likelihoodScale N)]
    have h4 : 2 * Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) ≤
        Real.exp (likelihoodScale N) * Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have h5 : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) := by linarith
    linarith
  have hfin : (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) *
      (((N : ℝ) ^ (n + 2) + 1) * Real.exp (-(A * likelihoodScale N)))) ≤ Real.exp (-(a * likelihoodScale N)) := by
    calc (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) *
          (((N : ℝ) ^ (n + 2) + 1) * Real.exp (-(A * likelihoodScale N))))
        ≤ Real.exp ((q₀ : ℝ) * (10 * likelihoodScale N)) * (Real.exp (17 * likelihoodScale N) *
          (Real.exp (likelihoodScale N) * Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) *
            Real.exp (-(A * likelihoodScale N)))) := by
          gcongr
      _ = Real.exp (-(a * likelihoodScale N)) := by
          simp only [← Real.exp_add]
          congr 1
          rw [hAdef]; ring
  have hBfin : productLaw F.E.f (L.I.from' back) N B ≤ ENNReal.ofReal (Real.exp (-(a * likelihoodScale N))) := by
    refine hBle.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsum_real]
    exact hfin
  refine ⟨(toMeasurable (productLaw F.E.f (L.I.from' back) N) B)ᶜ, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul, neg_mul]
    exact hBfin
  · intro Z hZ e z hz 𝒮 hcl D hD
    have hZB : Z ∉ B := fun h => hZ (subset_toMeasurable _ _ h)
    have hz0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) (hQ e).2.2.1
    have hmD : min D (N ^ (n + 2)) ∈ Finset.range (N ^ (n + 2) + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
    have hZb : Z ∉ sts_bad F L back κ n (Q e) (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N)
        ⌈A * likelihoodScale N⌉₊ ((min D (N ^ (n + 2)) : ℕ) : ℝ) z := fun h =>
      hZB (Set.mem_iUnion₂.2 ⟨e, Finset.mem_univ e, Set.mem_iUnion₂.2 ⟨z, hz, Set.mem_iUnion₂.2 ⟨_, hmD, h⟩⟩⟩)
    by_contra hlt
    have hlt' := not_le.1 hlt
    apply hZb
    rw [sts_bad, Set.mem_ofPred_eq]
    refine ⟨𝒮, fun τ hτ => hcl τ hτ, fun τ hτ => ?_, ?_⟩
    · have hle : (𝒮.filter fun σ => ∃ a b, σ a = τ b).card ≤ min D (N ^ (n + 2)) :=
        Nat.le_min.2 ⟨hD τ hτ, (Finset.card_le_univ _).trans hcardU.le⟩
      exact_mod_cast hle
    · have hk1 : ((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ) ≤ (A + 1) * likelihoodScale N := by
        have h1 := Nat.ceil_lt_add_one (mul_nonneg hApos.le hp0)
        nlinarith [hp1]
      have hDr : ((min D (N ^ (n + 2)) : ℕ) : ℝ) ≤ (D : ℝ) + 1 := by
        have : min D (N ^ (n + 2)) ≤ D + 1 := le_trans (min_le_left _ _) (Nat.le_succ D)
        exact_mod_cast this
      have hkD : ((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ) * ((min D (N ^ (n + 2)) : ℕ) : ℝ) ≤
          (A + 1) * likelihoodScale N * ((D : ℝ) + 1) :=
        mul_le_mul hk1 hDr (Nat.cast_nonneg _) (by positivity)
      have t1 : 0 ≤ Real.exp 1 * ((z / scRf N) ^ 2 * M e) := mul_nonneg hexp1.le hz0
      have t2 : 0 ≤ Real.exp 1 * C₀ * likelihoodScale N * ((D : ℝ) + 1) := by positivity
      have t3 : 0 ≤ Real.exp 1 * likelihoodScale N * (D : ℝ) := by positivity
      have t4 : 0 ≤ (A + 1) * ((z / scRf N) ^ 2 * M e) := mul_nonneg (by linarith) hz0
      have harith : Real.exp 1 * (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N)
          + ((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ) * ((min D (N ^ (n + 2)) : ℕ) : ℝ)
          ≤ (Real.exp 1 * C₀ + Real.exp 1 + A + 1) * ((z / scRf N) ^ 2 * M e + likelihoodScale N * ((D : ℝ) + 1)) := by
        nlinarith [hkD, t1, t2, t3, t4, hexp1]
      exact harith.trans hlt'.le

end ChaosF.Proofs
