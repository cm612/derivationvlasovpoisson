module

public import ChaosF.Section3.Proofs.GroupOmit
public import ChaosF.Section2.LikelihoodDefs

/-! # Omission of labels covered by batches, with the constants fixed (`GtOmitBase`)

For fixed `a, c > 0`, `Cg` and `m₀ ≥ 1`, the omission lemma `group_omit_proof` gives, for all large `N`,
a measurable event `G` of probability at least `1 - exp(-(a+2) p)` (`p = likelihoodScale N`) on which
a set `O` of at most `Ca p` labels meets every batch of `b₁` disjoint tuples.  The batch size is
`b₁ = ⌈(Cg+3)/c⌉₊ + 1`, the number of types is at most `(2N)^Cg` and the expected count is at most
`N^(-c)`; the numerical estimate is `gto_numeric`.  The corollary `gt_omit_base_sample` gives the
statement `SampleGood (a+1) 1` for a product law. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF

lemma gto_L_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ likelihoodScale N := by
  unfold likelihoodScale
  exact Real.one_le_rpow (by exact_mod_cast hN) (by unfold eta; norm_num)

lemma gto_L_nonneg (N : ℕ) : 0 ≤ likelihoodScale N := by
  unfold likelihoodScale
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- A batch size `b ≥ 1` with `Cg + 3 ≤ c b`. -/
lemma gto_batch (c : ℝ) (hc : 0 < c) (Cg : ℕ) : ∃ b : ℕ, 1 ≤ b ∧ (Cg : ℝ) + 3 ≤ c * b := by
  refine ⟨⌈((Cg : ℝ) + 3) / c⌉₊ + 1, by omega, ?_⟩
  have h1 : ((Cg : ℝ) + 3) / c ≤ ((⌈((Cg : ℝ) + 3) / c⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (((Cg : ℝ) + 3) / c)
    push_cast
    linarith
  rwa [div_le_iff₀ hc, mul_comm] at h1

/-- The numerical estimate: `D` types, `r` tuples of batches, and `N ≥ e (2^Cg e^b)`. -/
lemma gto_numeric (Cg b D r N : ℕ) (c : ℝ) (hb1 : 1 ≤ b) (hcb : (Cg : ℝ) + 3 ≤ c * b) (hN : 1 ≤ N)
    (hNK : Real.exp 1 * ((2 : ℝ) ^ Cg * Real.exp 1 ^ b) ≤ N) (hD : D ≤ (2 * N) ^ Cg) :
    (D : ℝ) ^ r * (Real.exp 1 * (N : ℝ) ^ (-c) / b) ^ (r * b) ≤ Real.exp (-(r : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN0.le _
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  -- the batch power of the expected count
  have hMb : ((N : ℝ) ^ (-c)) ^ b = (N : ℝ) ^ (-(c * b)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    ring
  set s : ℝ := (N : ℝ) ^ (-(c * b)) with hs_def
  have hs0 : 0 ≤ s := Real.rpow_nonneg hN0.le _
  -- `s N^(Cg+3) ≤ 1`
  have hsN : s * (N : ℝ) ^ (Cg + 3) ≤ 1 := by
    rw [hs_def, ← Real.rpow_natCast, ← Real.rpow_add hN0]
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    push_cast
    linarith
  set K : ℝ := (2 : ℝ) ^ Cg * Real.exp 1 ^ b with hK_def
  have hK0 : 0 ≤ K := by positivity
  have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hN1 (by norm_num)
  -- `K ≤ e^{-1} N^3`
  have hKe : K ≤ Real.exp (-1) * (N : ℝ) ^ 3 := by
    calc K = Real.exp (-1) * (Real.exp 1 * K) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-1) * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (hNK.trans hN3) (Real.exp_pos _).le
  -- `X = K s N^Cg ≤ e^{-1}`
  have hX : K * s * (N : ℝ) ^ Cg ≤ Real.exp (-1) := by
    have h3 : K * s * (N : ℝ) ^ Cg * (N : ℝ) ^ 3 ≤ Real.exp (-1) * (N : ℝ) ^ 3 := by
      calc K * s * (N : ℝ) ^ Cg * (N : ℝ) ^ 3 = K * (s * (N : ℝ) ^ (Cg + 3)) := by ring
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hsN hK0
        _ = K := mul_one K
        _ ≤ Real.exp (-1) * (N : ℝ) ^ 3 := hKe
    exact le_of_mul_le_mul_right h3 (by positivity)
  set X : ℝ := K * s * (N : ℝ) ^ Cg with hX_def
  have hX0 : 0 ≤ X := by positivity
  -- the bound on the power
  have hDr : (D : ℝ) ^ r ≤ ((2 : ℝ) ^ Cg * (N : ℝ) ^ Cg) ^ r := by
    have hD' : (D : ℝ) ≤ (2 : ℝ) ^ Cg * (N : ℝ) ^ Cg := by
      have : (D : ℝ) ≤ ((2 * N) ^ Cg : ℕ) := by exact_mod_cast hD
      push_cast at this
      rw [mul_pow] at this
      exact this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hD' r
  have hstep1 : Real.exp 1 * (N : ℝ) ^ (-c) / b ≤ Real.exp 1 * (N : ℝ) ^ (-c) :=
    div_le_self (mul_nonneg hexp1.le hM0) hbR
  have hstep2 : (Real.exp 1 * (N : ℝ) ^ (-c) / b) ^ (r * b) ≤ (Real.exp 1 * (N : ℝ) ^ (-c)) ^ (r * b) :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg hexp1.le hM0) (Nat.cast_nonneg _)) hstep1 _
  have hsplit : (Real.exp 1 * (N : ℝ) ^ (-c)) ^ (r * b) = (Real.exp 1 ^ b) ^ r * (((N : ℝ) ^ (-c)) ^ b) ^ r := by
    rw [mul_pow, pow_mul', pow_mul']
  calc (D : ℝ) ^ r * (Real.exp 1 * (N : ℝ) ^ (-c) / b) ^ (r * b)
      ≤ ((2 : ℝ) ^ Cg * (N : ℝ) ^ Cg) ^ r * (Real.exp 1 * (N : ℝ) ^ (-c)) ^ (r * b) :=
        mul_le_mul hDr hstep2 (pow_nonneg (div_nonneg (mul_nonneg hexp1.le hM0) (Nat.cast_nonneg _)) _)
          (pow_nonneg (by positivity) _)
    _ = ((2 : ℝ) ^ Cg * (N : ℝ) ^ Cg) ^ r * ((Real.exp 1 ^ b) ^ r * (((N : ℝ) ^ (-c)) ^ b) ^ r) := by
        rw [hsplit]
    _ = X ^ r := by
        rw [hMb, hX_def, hK_def]
        ring
    _ ≤ (Real.exp (-1)) ^ r := pow_le_pow_left₀ hX0 hX r
    _ = Real.exp (-(r : ℝ)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- **The abstract omission lemma with fixed constants.** -/
theorem gt_omit_base (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (Cg m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∃ b₁ : ℕ, 1 ≤ b₁ ∧ ∃ Ca : ℝ, 0 < Ca ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
        (Ty : Type) [Fintype Ty] (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α)),
        Fintype.card Ty ≤ (2 * N) ^ Cg →
        (∀ σ : Ty, ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
          (Measure.pi (fun _ : Fin (n + 1) => μ) (E σ n)).toReal ≤ (N : ℝ) ^ (-c)) →
        ∃ G : Set (Fin N → α), MeasurableSet G ∧
          Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * likelihoodScale N)) ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b₁ Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O := by
  obtain ⟨b, hb1, hcb⟩ := gto_batch c hc Cg
  refine ⟨b, hb1, ((a + 3) * b * m₀ : ℝ), by positivity, ⌈Real.exp 1 * ((2 : ℝ) ^ Cg * Real.exp 1 ^ b)⌉₊ + 1,
    fun N hN α _ μ _ Ty _ E hcard hM => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNK : Real.exp 1 * ((2 : ℝ) ^ Cg * Real.exp 1 ^ b) ≤ N := by
    have h1 := Nat.le_ceil (Real.exp 1 * ((2 : ℝ) ^ Cg * Real.exp 1 ^ b))
    have h2 : ((⌈Real.exp 1 * ((2 : ℝ) ^ Cg * Real.exp 1 ^ b)⌉₊ : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (by omega : ⌈Real.exp 1 * ((2 : ℝ) ^ Cg * Real.exp 1 ^ b)⌉₊ ≤ N)
    linarith
  have hp1 : (1 : ℝ) ≤ likelihoodScale N := gto_L_one N hN1
  have hp0 : 0 ≤ likelihoodScale N := gto_L_nonneg N
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈(a + 2) * likelihoodScale N⌉₊ := ⟨_, rfl⟩
  have hrge : (a + 2) * likelihoodScale N ≤ r := by
    rw [hr]; exact Nat.le_ceil _
  have hrlt : (r : ℝ) < (a + 2) * likelihoodScale N + 1 := by
    rw [hr]; exact Nat.ceil_lt_add_one (by positivity)
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by nlinarith
    exact_mod_cast this
  obtain ⟨G, hGm, hGb, hG⟩ :=
    group_omit_proof μ (Ty := Ty) (N := N) hm₀ E ((N : ℝ) ^ (-c)) (Real.rpow_nonneg (by positivity) _) hM b r hb1 hr1
  refine ⟨G, hGm, ?_, ?_⟩
  · refine hGb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((Fintype.card Ty : ℕ) : ℝ) ^ r * (Real.exp 1 * (N : ℝ) ^ (-c) / b) ^ (r * b)
        ≤ Real.exp (-(r : ℝ)) :=
      gto_numeric Cg b (Fintype.card Ty) r N c hb1 hcb hN1 hNK hcard
    refine hcard.trans (Real.exp_le_exp.2 ?_)
    linarith
  · intro Z hZ
    obtain ⟨O, hOlt, hOs⟩ := hG Z hZ
    refine ⟨O, ?_, fun σ B hB => hOs σ B hB⟩
    have hOr : (O.card : ℝ) < (r : ℝ) * b * m₀ := by exact_mod_cast hOlt
    have hrA : (r : ℝ) ≤ (a + 3) * likelihoodScale N := by nlinarith
    have hbm : (0 : ℝ) ≤ (b : ℝ) * m₀ := by positivity
    have h2 : (r : ℝ) * b * m₀ ≤ (a + 3) * likelihoodScale N * b * m₀ := by
      have := mul_le_mul_of_nonneg_right hrA hbm
      linarith [this]
    have : ((a + 3) * b * m₀ : ℝ) * likelihoodScale N = (a + 3) * likelihoodScale N * b * m₀ := by ring
    rw [this]
    linarith

/-- **The omission lemma as a `SampleGood` event of a product law.** -/
theorem gt_omit_base_sample (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (Cg m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∃ b₁ : ℕ, 1 ≤ b₁ ∧ ∃ Ca : ℝ, 0 < Ca ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t₀ : ℝ), IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) →
        (∀ M : ℕ, RepulsiveChaos.productLaw f t₀ M = Measure.pi (fun _ : Fin M => RepulsiveChaos.markLaw f t₀)) →
        ∀ (Ty : Type) [Fintype Ty] (E : Ty → (n : ℕ) → Set (Fin (n + 1) → Phase)),
        Fintype.card Ty ≤ (2 * N) ^ Cg →
        (∀ σ : Ty, ∑ n ∈ Finset.range m₀, (N : ℝ) ^ (n + 1) *
          (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) (E σ n)).toReal ≤ (N : ℝ) ^ (-c)) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ σ : Ty, ∀ B : Finset (GoTup N m₀), GoBatch E b₁ Z σ B → ∃ x ∈ B, ∃ j, x.2 j ∈ O := by
  obtain ⟨b, hb1, Ca, hCa, N₀, hN₀⟩ := gt_omit_base a c ha hc Cg m₀ hm₀
  refine ⟨b, hb1, Ca, hCa, N₀, fun N hN f t₀ hμ hprod Ty _ E hcard hM => ?_⟩
  obtain ⟨G, hGm, hGb, hG⟩ := hN₀ N hN Phase (RepulsiveChaos.markLaw f t₀) (Ty := Ty) E hcard hM
  refine ⟨G, ⟨hGm, ?_⟩, hG⟩
  rw [hprod N]
  refine hGb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [one_mul]
  apply Real.exp_le_exp.2
  have := gto_L_nonneg N
  nlinarith

end ChaosF.Proofs
