module
public import RepulsiveChaos.Blocks.Regular.Assembly

/-! Crossing partner count by speed bin (RC3). Upstream of `Blocks/Impulse.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- (RC3 strong form, used by RC6) Count of labels `j` that are inactive, with `i`, at some time of `[a,v]` (no condition at `v`): fix `i` and `a ≤ v ≤ len`, `U > 0`.  The number of labels `j ∉ blockActive b es v`, with initial relative speed in `[U, 2U)` to `i`
whose physical path comes within `gR` of `i`'s on `[a,v]` is `≤ C L³ (1 + (v-a) U/gR)` (slices of free time `gR/(8U)`, regular displacement `C₀H² < gR/10`, `≤ Cb L³` labels per free `10 gR`-ball). -/
theorem crossing_partner_count_strong (δ Cb C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cb*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ i : Fin N, ∀ a v : ℝ, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ U : ℝ, 0 < U →
      ((Finset.univ.filter (fun j => ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, j ∉ blockActive b es u ∧ i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)).card:ℝ) ≤
        C*(logScale N)^3*(1+(v-a)*U/groupRadius N) := by
  refine ⟨8 * |Cb|+1, by positivity, 2 + ⌈Real.exp (10* |C₀|)⌉₊, ?_⟩
  intro N hN b hbδ hbC hgood hlen hball es hes i a v ha hv U hU
  have hN2 : 2 ≤ N := by omega
  have hNR : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hsd : 0 < spacingD N := by
    unfold spacingD; exact Real.rpow_pos_of_pos hNpos _
  have hL0 : 0 < logScale N := by
    unfold logScale; exact Real.log_pos (by linarith)
  have hGdef : groupRadius N = logScale N * spacingD N := rfl
  have hGpos : 0 < groupRadius N := by rw [hGdef]; exact mul_pos hL0 hsd
  have hexpN : Real.exp (10* |C₀|) ≤ (N:ℝ) := by
    have h1 : Real.exp (10* |C₀|) ≤ ((⌈Real.exp (10* |C₀|)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp (10* |C₀|)⌉₊ : ℕ) : ℝ) ≤ (N:ℝ) := by
      have : ⌈Real.exp (10* |C₀|)⌉₊ ≤ N := by omega
      exact_mod_cast this
    linarith
  have hL : 10* |C₀| ≤ logScale N := by
    have h3 : Real.log (Real.exp (10* |C₀|)) ≤ Real.log (2*(N:ℝ)) :=
      Real.log_le_log (Real.exp_pos _) (by linarith)
    rw [Real.log_exp] at h3
    unfold logScale; exact h3
  have hs0 : 0 ≤ spacingD N := hsd.le
  have hH : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hHH : blockH N * blockH N = spacingD N := by
    unfold blockH; exact Real.mul_self_sqrt hs0
  have hs0C : |C₀| * spacingD N ≤ groupRadius N / 10 := by
    rw [hGdef]
    have := mul_le_mul_of_nonneg_right hL hsd.le
    linarith
  -- displacement from free motion, for labels inactive at time `s`
  have dev : ∀ s ∈ Icc 0 b.len, ∀ j, j ∉ blockActive b es s →
      ‖(blockPath b s j).1 - freePosition (blockInitial b) s j‖ ≤ |C₀| * spacingD N := by
    intro s hs j hj
    have h := regular_displacement b hgood es hes s hs j hj
    have hs1 : s ≤ blockH N := le_trans hs.2 hlen
    have hC : b.C₀ ≤ |C₀| := by rw [hbC]; exact le_abs_self _
    have hs0' : 0 ≤ s := hs.1
    have e1 : b.C₀ * blockH N ≤ |C₀| * blockH N := mul_le_mul_of_nonneg_right hC hH
    have e2 : b.C₀ * blockH N * s ≤ |C₀| * blockH N * s := mul_le_mul_of_nonneg_right e1 hs0'
    have e3 : |C₀| * blockH N * s ≤ |C₀| * (blockH N * blockH N) := by
      have h4 : blockH N * s ≤ blockH N * blockH N := mul_le_mul_of_nonneg_left hs1 hH
      calc |C₀| * blockH N * s = |C₀| * (blockH N * s) := by ring
        _ ≤ |C₀| * (blockH N * blockH N) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    rw [hHH] at e3
    linarith
  obtain ⟨ΔT, hΔT⟩ : ∃ d : ℝ, d = groupRadius N / (8*U) := ⟨_, rfl⟩
  have hΔpos : 0 < ΔT := by rw [hΔT]; exact div_pos hGpos (by linarith)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ k, g k = a + (k:ℝ)*ΔT := ⟨fun k => a + (k:ℝ)*ΔT, fun k => rfl⟩
  have ha0 : 0 ≤ a := ha.1
  have hav : a ≤ v := hv.1
  have hv_len : v ≤ b.len := hv.2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊(v-a)/ΔT⌋₊ := ⟨_, rfl⟩
  have hgmem : ∀ k : ℕ, k ≤ K → g k ∈ Icc 0 b.len := by
    intro k hk
    rw [hg]
    have hKle : (K:ℝ) ≤ (v-a)/ΔT := by
      rw [hK]; exact Nat.floor_le (div_nonneg (by linarith) hΔpos.le)
    have hkK : (k:ℝ) ≤ K := by exact_mod_cast hk
    have hk' : (k:ℝ) ≤ (v-a)/ΔT := le_trans hkK hKle
    have hkΔ : (k:ℝ)*ΔT ≤ v - a := by rwa [le_div_iff₀ hΔpos] at hk'
    have hk0 : 0 ≤ (k:ℝ)*ΔT := mul_nonneg (Nat.cast_nonneg _) hΔpos.le
    exact ⟨by linarith, by linarith⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Finset (Fin N), ∀ k, T k = Finset.univ.filter (fun j => j ∉ b.omitted ∧
      ‖freePosition (blockInitial b) (g k) j - (blockPath b (g k) i).1‖ ≤ 10*groupRadius N) :=
    ⟨_, fun k => rfl⟩
  have hcardT : ∀ k, k ≤ K → ((T k).card : ℝ) ≤ |Cb| * (logScale N)^3 := by
    intro k hk
    rw [hT k]
    have h1 := hball (g k) (hgmem k hk) (blockPath b (g k) i).1
    have hL3 : 0 ≤ (logScale N)^3 := pow_nonneg hL0.le 3
    have h2 : Cb * (logScale N)^3 ≤ |Cb| * (logScale N)^3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hL3
    linarith
  have hsub : (Finset.univ.filter (fun j => ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, j ∉ blockActive b es u ∧ i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)) ⊆
        (Finset.range (K+1)).biUnion T := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨_, _, _, hs2, u, hu, hjU, hiu, hduv⟩ := hj
    have hu_a : a ≤ u := hu.1
    have hu_v : u ≤ v := hu.2
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(u-a)/ΔT⌋₊ := ⟨_, rfl⟩
    have hk_nonneg : 0 ≤ (u-a)/ΔT := div_nonneg (by linarith) hΔpos.le
    have hkfl : (k:ℝ) ≤ (u-a)/ΔT := by rw [hk]; exact Nat.floor_le hk_nonneg
    have hklt : (u-a)/ΔT < (k:ℝ) + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
    have hkK : k ≤ K := by
      rw [hk, hK]
      apply Nat.floor_mono
      exact div_le_div_of_nonneg_right (by linarith) hΔpos.le
    have hkΔ : (k:ℝ)*ΔT ≤ u - a := by rwa [le_div_iff₀ hΔpos] at hkfl
    have hu_ΔT : u - a < ((k:ℝ)+1)*ΔT := by rwa [div_lt_iff₀ hΔpos] at hklt
    have hexp : ((k:ℝ)+1)*ΔT = (k:ℝ)*ΔT + ΔT := by ring
    have hgk_le : g k ≤ u := by rw [hg]; linarith
    have hgk_gt : u - g k < ΔT := by rw [hg]; linarith
    have hgk_mem : g k ∈ Icc 0 b.len := hgmem k hkK
    have hiA : i ∉ blockActive b es (g k) := fun h => hiu (blockActive_mono b es hgk_le h)
    have hjA : j ∉ blockActive b es (g k) :=
      fun h => hjU (blockActive_mono b es hgk_le h)
    have hu_mem : u ∈ Icc 0 b.len := ⟨le_trans ha0 hu_a, le_trans hu_v hv_len⟩
    have hjAu : j ∉ blockActive b es u := hjU
    have hiDev := dev (g k) hgk_mem i hiA
    have hjDev := dev (g k) hgk_mem j hjA
    have huiDev := dev u hu_mem i hiu
    have hujDev := dev u hu_mem j hjAu
    unfold pairDist at hduv
    unfold pairSpeed at hs2
    -- relative free displacement, time-shifted from `u` to `g k`
    have key : freePosition (blockInitial b) (g k) j - freePosition (blockInitial b) (g k) i
        = (freePosition (blockInitial b) u j - freePosition (blockInitial b) u i)
          + ((g k) - u) • ((blockInitial b j).2 - (blockInitial b i).2) := by
      unfold freePosition
      simp only [sub_smul, smul_sub]
      abel
    have hFU : ‖freePosition (blockInitial b) u j - freePosition (blockInitial b) u i‖ ≤
        groupRadius N + 2*(|C₀| * spacingD N) := by
      have e : freePosition (blockInitial b) u j - freePosition (blockInitial b) u i
          = (freePosition (blockInitial b) u j - (blockPath b u j).1)
            + ((blockPath b u j).1 - (blockPath b u i).1)
            + ((blockPath b u i).1 - freePosition (blockInitial b) u i) := by abel
      rw [e]
      have t1 : ‖freePosition (blockInitial b) u j - (blockPath b u j).1‖ ≤ |C₀| * spacingD N := by
        rw [norm_sub_rev]; exact hujDev
      have t2 : ‖(blockPath b u j).1 - (blockPath b u i).1‖ ≤ groupRadius N := by
        rw [norm_sub_rev]; exact hduv
      have t3 : ‖(blockPath b u i).1 - freePosition (blockInitial b) u i‖ ≤ |C₀| * spacingD N := huiDev
      have n1 := norm_add_le ((freePosition (blockInitial b) u j - (blockPath b u j).1)
          + ((blockPath b u j).1 - (blockPath b u i).1)) ((blockPath b u i).1 - freePosition (blockInitial b) u i)
      have n2 := norm_add_le (freePosition (blockInitial b) u j - (blockPath b u j).1)
          ((blockPath b u j).1 - (blockPath b u i).1)
      linarith [t1, t2, t3, n1, n2]
    have hStep : ‖freePosition (blockInitial b) (g k) j - freePosition (blockInitial b) (g k) i‖ ≤
        groupRadius N + 2*(|C₀| * spacingD N) + groupRadius N/4 := by
      rw [key]
      have n := norm_add_le (freePosition (blockInitial b) u j - freePosition (blockInitial b) u i)
        (((g k) - u) • ((blockInitial b j).2 - (blockInitial b i).2))
      have n2 : ‖((g k) - u) • ((blockInitial b j).2 - (blockInitial b i).2)‖ ≤ groupRadius N/4 := by
        rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
        have habs : |(g k) - u| ≤ ΔT := by
          rw [abs_le]; constructor <;> linarith
        have hv' : ‖(blockInitial b i).2 - (blockInitial b j).2‖ ≤ 2*U := hs2.le
        calc |(g k) - u| * ‖(blockInitial b i).2 - (blockInitial b j).2‖ ≤ ΔT * (2*U) :=
              mul_le_mul habs hv' (norm_nonneg _) hΔpos.le
          _ = groupRadius N/4 := by rw [hΔT]; field_simp; ring
      linarith [n, n2, hFU]
    have hmem : j ∈ T (k) := by
      rw [hT k, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hjA (omitted_subset_active b es (g k) j h), ?_⟩
      have e2 : freePosition (blockInitial b) (g k) j - (blockPath b (g k) i).1
          = (freePosition (blockInitial b) (g k) j - freePosition (blockInitial b) (g k) i)
            + (freePosition (blockInitial b) (g k) i - (blockPath b (g k) i).1) := by abel
      have hiDev' : ‖freePosition (blockInitial b) (g k) i - (blockPath b (g k) i).1‖ ≤ |C₀| * spacingD N := by
        rw [norm_sub_rev]; exact hiDev
      rw [e2]
      have n3 := norm_add_le (freePosition (blockInitial b) (g k) j - freePosition (blockInitial b) (g k) i)
        (freePosition (blockInitial b) (g k) i - (blockPath b (g k) i).1)
      linarith [n3, hStep, hiDev', hs0C]
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (by omega), hmem⟩
  -- counting over the slices
  have hc1 : ((Finset.univ.filter (fun j => ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, j ∉ blockActive b es u ∧ i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)).card : ℝ) ≤
        (((Finset.range (K+1)).biUnion T).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc2 : (((Finset.range (K+1)).biUnion T).card : ℝ) ≤
      ∑ k ∈ Finset.range (K+1), ((T k).card : ℝ) := by
    have := Finset.card_biUnion_le (s := Finset.range (K+1)) (t := T)
    exact_mod_cast this
  have hc4 : ∑ k ∈ Finset.range (K+1), ((T k).card : ℝ) ≤
      ∑ k ∈ Finset.range (K+1), |Cb| * (logScale N)^3 :=
    Finset.sum_le_sum (fun k hk => hcardT k (by have := Finset.mem_range.1 hk; omega))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hc4
  -- the number of slices
  set X : ℝ := (v-a)*U/groupRadius N with hXdef
  have hX0 : 0 ≤ X := div_nonneg (mul_nonneg (by linarith) hU.le) hGpos.le
  have hdiv : (v-a)/ΔT = 8*X := by
    rw [hΔT, hXdef]; field_simp
  have hKle : (K:ℝ) ≤ (v-a)/ΔT := by
    rw [hK]; exact Nat.floor_le (div_nonneg (by linarith) hΔpos.le)
  have hKX : ((K:ℝ)+1) ≤ 8*(1+X) := by linarith
  have hL3 : 0 ≤ (logScale N)^3 := pow_nonneg hL0.le 3
  have hM : 0 ≤ (logScale N)^3*(1+X) := mul_nonneg hL3 (by linarith)
  have hfin1 : (((K:ℕ):ℝ)+1) * (|Cb| * (logScale N)^3) ≤ 8*(1+X) * (|Cb| * (logScale N)^3) :=
    mul_le_mul_of_nonneg_right hKX (mul_nonneg (abs_nonneg _) hL3)
  have eq : (8 * |Cb|+1)*(logScale N)^3*(1+X) = 8*(1+X)*(|Cb| * (logScale N)^3) + (logScale N)^3*(1+X) := by
    ring
  have hcast : ((K + 1 : ℕ) : ℝ) = (K:ℝ)+1 := by push_cast; ring
  rw [hcast] at hc4
  linarith [hc1, hc2, hc4, hfin1, eq, hM]

/-- (RC3) Count of crossing partners by speed bin (deterministic from the free-ball hypothesis): fix `i` and `a ≤ v ≤ len`, `U > 0`.  The number of labels `j ∉ blockActive b es v`, with initial relative speed in `[U, 2U)` to `i`
whose physical path comes within `gR` of `i`'s on `[a,v]` is `≤ C L³ (1 + (v-a) U/gR)` (slices of free time `gR/(8U)`, regular displacement `C₀H² < gR/10`, `≤ Cb L³` labels per free `10 gR`-ball). -/
theorem crossing_partner_count (δ Cb C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.C₀ = C₀ → b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cb*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ i : Fin N, ∀ a v : ℝ, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ U : ℝ, 0 < U →
      ((Finset.univ.filter (fun j => j ∉ blockActive b es v ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)).card:ℝ) ≤
        C*(logScale N)^3*(1+(v-a)*U/groupRadius N) := by
  obtain ⟨C, hC, N₀, hstrong⟩ := crossing_partner_count_strong δ Cb C₀ hδ hδ'
  refine ⟨C, hC, N₀, fun N hN b hbδ hbC hgood hlen hball es hes i a v ha hv U hU => ?_⟩
  refine le_trans ?_ (hstrong N hN b hbδ hbC hgood hlen hball es hes i a v ha hv U hU)
  have hsubset : (Finset.univ.filter (fun j => j ∉ blockActive b es v ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)) ⊆
      (Finset.univ.filter (fun j => ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
        U ≤ pairSpeed (blockInitial b) i j ∧ pairSpeed (blockInitial b) i j < 2*U ∧
        ∃ u ∈ Icc a v, j ∉ blockActive b es u ∧ i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N)) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨_, hjv, hsl, h1, h2, u, hu, hiu, hd⟩ := hj
    exact ⟨Finset.mem_univ _, hsl, h1, h2, u, hu,
      fun h => hjv (blockActive_mono b es hu.2 h), hiu, hd⟩
  exact_mod_cast Nat.cast_le.2 (Finset.card_le_card hsubset)

end RepulsiveChaos
