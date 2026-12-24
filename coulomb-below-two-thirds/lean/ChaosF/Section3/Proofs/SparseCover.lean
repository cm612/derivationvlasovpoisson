module

public import ChaosF.Section3.SparseDefs
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Part F, Section 3: covering facts for the sparse part (lattices of mesh `V`, sizes)

Rounding to the lattice, the number of lattice points of mesh `V` in a ball of radius `ρ V`, and the dyadic sizes. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical

/-- Rounding: every phase point is within `V` of a lattice point of mesh `V`. -/
lemma sp_nearest {V : ℝ} (hV : 0 < V) (z : Phase) : ∃ c, IsLattice V c ∧ ‖z - c‖ ≤ V := by
  refine ⟨(WithLp.toLp 2 (fun i => V * (round (z.1 i / V) : ℝ)),
    WithLp.toLp 2 (fun i => V * (round (z.2 i / V) : ℝ))),
    ⟨fun i => round (z.1 i / V), fun i => round (z.2 i / V), fun i => rfl, fun i => rfl⟩, ?_⟩
  have key : ∀ x : Pos, (∀ i, |x i| ≤ V / 2) → ‖x‖ ≤ V := by
    intro x hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    simp only [Real.norm_eq_abs]
    rw [Fin.sum_univ_three]
    have h0 : |x 0| ^ 2 ≤ (V / 2) ^ 2 := by gcongr; exact hx 0
    have h1 : |x 1| ^ 2 ≤ (V / 2) ^ 2 := by gcongr; exact hx 1
    have h2 : |x 2| ^ 2 ≤ (V / 2) ^ 2 := by gcongr; exact hx 2
    nlinarith
  have hc : ∀ x : ℝ, |x - V * (round (x / V) : ℝ)| ≤ V / 2 := by
    intro x
    have : x - V * (round (x / V) : ℝ) = V * (x / V - round (x / V)) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hV]
    have := abs_sub_round (x / V)
    nlinarith
  rw [Prod.norm_def]
  apply max_le
  · apply key
    intro i
    simp only [Prod.fst_sub, PiLp.sub_apply]
    exact hc _
  · apply key
    intro i
    simp only [Prod.snd_sub, PiLp.sub_apply]
    exact hc _


/-- A lattice point has integer coordinates in the units `V`. -/
lemma lat_floor {V : ℝ} (hV : 0 < V) {c : Phase} (hc : IsLattice V c) (i : Fin 3) :
    c.1 i = V * (⌊c.1 i / V⌋ : ℝ) ∧ c.2 i = V * (⌊c.2 i / V⌋ : ℝ) := by
  obtain ⟨a, b, ha, hb⟩ := hc
  have h1 : c.1 i / V = (a i : ℝ) := by rw [ha i]; field_simp
  have h2 : c.2 i / V = (b i : ℝ) := by rw [hb i]; field_simp
  rw [h1, h2, Int.floor_intCast, Int.floor_intCast, ha i, hb i]
  exact ⟨rfl, rfl⟩

/-- Integers within `ρ` of `u` (in units): at most `2ρ + 2` of them. -/
lemma card_Icc_floor_le {u ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((Finset.Icc ⌊u - ρ⌋ ⌊u + ρ⌋).card : ℝ) ≤ 2 * ρ + 2 := by
  have h1 : ⌊u - ρ⌋ ≤ ⌊u + ρ⌋ + 1 := by
    have := Int.floor_mono (show u - ρ ≤ u + ρ by linarith); omega
  have h2 := Int.card_Icc_of_le (a := ⌊u - ρ⌋) (b := ⌊u + ρ⌋) h1
  have h3 : ((Finset.Icc ⌊u - ρ⌋ ⌊u + ρ⌋).card : ℝ) = ((⌊u + ρ⌋ + 1 - ⌊u - ρ⌋ : ℤ) : ℝ) := by
    exact_mod_cast h2
  rw [h3]
  have f1 := Int.floor_le (u + ρ)
  have f2 := Int.sub_one_lt_floor (u - ρ)
  push_cast
  linarith

/-- Coordinates of points within `ρ V` have floors within `ρ` of each other. -/
lemma floor_within {x y V ρ : ℝ} (hV : 0 < V) (h : |x - y| ≤ ρ * V) :
    ⌊x / V - ρ⌋ ≤ ⌊y / V⌋ ∧ ⌊y / V⌋ ≤ ⌊x / V + ρ⌋ := by
  have h' : |x / V - y / V| ≤ ρ := by
    rw [← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV]
    exact h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  exact ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩

/-- The lattice points of mesh `V` within `ρ V` of a phase point are at most `4096 ρ⁶`. -/
lemma sp_overlap : ∃ C : ℝ, 0 < C ∧ ∀ V ρ : ℝ, 0 < V → 1 ≤ ρ → ∀ z : Phase, ∀ S : Finset Phase,
    (∀ c ∈ S, IsLattice V c ∧ ‖z - c‖ ≤ ρ * V) → (S.card : ℝ) ≤ C * ρ ^ 6 := by
  refine ⟨4096, by norm_num, ?_⟩
  intro V ρ hV hρ z S hS
  have hcomp : ∀ c ∈ S, ∀ i, |z.1 i - c.1 i| ≤ ρ * V ∧ |z.2 i - c.2 i| ≤ ρ * V := by
    intro c hc i
    have h1 : ‖z.1 - c.1‖ ≤ ‖z - c‖ := by
      rw [Prod.norm_def, Prod.fst_sub]; exact le_max_left _ _
    have h2 : ‖z.2 - c.2‖ ≤ ‖z - c‖ := by
      rw [Prod.norm_def, Prod.snd_sub]; exact le_max_right _ _
    have e1 := (PiLp.norm_apply_le (z.1 - c.1) i).trans h1
    have e2 := (PiLp.norm_apply_le (z.2 - c.2) i).trans h2
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at e1 e2
    exact ⟨e1.trans (hS c hc).2, e2.trans (hS c hc).2⟩
  let ψ : Phase → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun c => ((fun i => ⌊c.1 i / V⌋), (fun i => ⌊c.2 i / V⌋))
  let T : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
    (Fintype.piFinset fun i => Finset.Icc ⌊z.1 i / V - ρ⌋ ⌊z.1 i / V + ρ⌋) ×ˢ
      (Fintype.piFinset fun i => Finset.Icc ⌊z.2 i / V - ρ⌋ ⌊z.2 i / V + ρ⌋)
  have hmaps : ∀ c ∈ S, ψ c ∈ T := by
    intro c hc
    simp only [T, ψ, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun i => floor_within hV (hcomp c hc i).1, fun i => floor_within hV (hcomp c hc i).2⟩
  have hinj : Set.InjOn ψ S := by
    intro c hc c' hc' heq
    simp only [ψ, Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hl := hS c hc
    have hl' := hS c' hc'
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · rw [(lat_floor hV hl.1 i).1, (lat_floor hV hl'.1 i).1]
      rw [congrFun h1 i]
    · rw [(lat_floor hV hl.1 i).2, (lat_floor hV hl'.1 i).2]
      rw [congrFun h2 i]
  have hcard := Finset.card_le_card_of_injOn ψ hmaps hinj
  have hTcard : (T.card : ℝ) ≤ (4 * ρ) * (4 * ρ) * (4 * ρ) * ((4 * ρ) * (4 * ρ) * (4 * ρ)) := by
    simp only [T, Finset.card_product, Fintype.card_piFinset, Fin.prod_univ_three]
    push_cast
    have hk : ∀ u : ℝ, ((Finset.Icc ⌊u - ρ⌋ ⌊u + ρ⌋).card : ℝ) ≤ 4 * ρ := fun u =>
      (card_Icc_floor_le (u := u) (by linarith)).trans (by linarith)
    gcongr
    all_goals exact hk _
  have : (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
  calc (S.card : ℝ) ≤ (T.card : ℝ) := this
    _ ≤ (4 * ρ) * (4 * ρ) * (4 * ρ) * ((4 * ρ) * (4 * ρ) * (4 * ρ)) := hTcard
    _ = 4096 * ρ ^ 6 := by ring

/-! ### Sizes -/

section Sizes

variable (P : Params) (N : ℕ)

/-- Every scale between `W_r` and `R_max` is bounded by a size, at most twice as large. -/
lemma sp_size_exists (hWr : 0 < P.Wr) {x : ℝ} (hx1 : P.Wr ≤ x) (hx2 : x ≤ P.Rmax N) :
    ∃ V, P.IsSize N V ∧ x ≤ V ∧ V < 2 * x := by
  by_cases h0 : x ≤ P.Wr
  · refine ⟨P.Wr, ⟨0, by simp, Or.inl rfl⟩, by linarith, by linarith⟩
  push Not at h0
  have hex : ∃ l : ℕ, x ≤ 2 ^ l * P.Wr := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (x / P.Wr) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hWr] at hn
    exact hn.le
  classical
  set l0 := Nat.find hex with hl0
  have hspec : x ≤ 2 ^ l0 * P.Wr := Nat.find_spec hex
  have hl0ne : l0 ≠ 0 := by
    intro h
    rw [h] at hspec
    simp only [pow_zero, one_mul] at hspec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hl0ne
  have hmin : ¬ x ≤ 2 ^ k * P.Wr := by
    have := Nat.find_min hex (show k < l0 by omega)
    exact this
  push Not at hmin
  refine ⟨2 ^ (k + 1) * P.Wr, ⟨k + 1, rfl, Or.inr ?_⟩, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    linarith
  · rw [hk] at hspec; exact hspec
  · rw [pow_succ]
    linarith

/-- Every size lies between `W_r` and `max W_r (2 R_max)`. -/
lemma sp_size_bounds (hWr : 0 < P.Wr) {V : ℝ} (hV : P.IsSize N V) :
    P.Wr ≤ V ∧ V ≤ max P.Wr (2 * P.Rmax N) := by
  obtain ⟨l, rfl, hl⟩ := hV
  have h1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  refine ⟨by nlinarith, ?_⟩
  rcases hl with h | h
  · subst h
    simp only [pow_zero, one_mul]
    exact le_max_left _ _
  · cases l with
    | zero => simp only [pow_zero, one_mul]; exact le_max_left _ _
    | succ k =>
      simp only [Nat.add_sub_cancel] at h
      have : (2:ℝ) ^ (k + 1) * P.Wr = 2 * (2 ^ k * P.Wr) := by ring
      rw [this]
      have : 2 * (2 ^ k * P.Wr) ≤ 2 * P.Rmax N := by linarith
      exact this.trans (le_max_right _ _)

end Sizes

/-- The number of sizes is logarithmic when `R_max ≤ N^{2m} W_r`. -/
lemma sp_size_count (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ P : Params, 0 < P.Wr →
    P.Rmax N ≤ (N : ℝ) ^ (2 * m) * P.Wr →
    ∃ S : Finset ℝ, (∀ V, P.IsSize N V → V ∈ S) ∧ (S.card : ℝ) ≤ C * logScale N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * m / Real.log 2 + 2, by positivity, ?_⟩
  intro N hN P hWr hR
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLg : 1 ≤ Real.log (2 * (N : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  set X : ℝ := 2 * m * Real.log (2 * (N : ℝ)) / Real.log 2 with hX
  set K : ℕ := ⌈X⌉₊ with hK
  -- every size index is at most `K`
  have hidx : ∀ l : ℕ, (2 : ℝ) ^ (l - 1) * P.Wr < P.Rmax N → l - 1 < K := by
    intro l h
    have h2 : (2 : ℝ) ^ (l - 1) < (N : ℝ) ^ (2 * m) := by
      have h' : (2 : ℝ) ^ (l - 1) * P.Wr < (N : ℝ) ^ (2 * m) * P.Wr := h.trans_le hR
      exact lt_of_mul_lt_mul_right h' hWr.le
    have hpow : (2 : ℝ) ^ (l - 1) < (2 * (N : ℝ)) ^ (2 * m) :=
      lt_of_lt_of_le h2 (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have h3 := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    have h4 : ((l - 1 : ℕ) : ℝ) < X := by
      rw [hX, lt_div_iff₀ hlog2]
      nlinarith
    have h5 : X ≤ (K : ℝ) := Nat.le_ceil X
    have h6 : ((l - 1 : ℕ) : ℝ) < (K : ℝ) := lt_of_lt_of_le h4 h5
    exact_mod_cast h6
  refine ⟨(Finset.range (K + 1)).image (fun l : ℕ => (2 : ℝ) ^ l * P.Wr), ?_, ?_⟩
  · intro V hV
    obtain ⟨l, rfl, hl⟩ := hV
    refine Finset.mem_image.2 ⟨l, Finset.mem_range.2 ?_, rfl⟩
    rcases hl with h | h
    · omega
    · have := hidx l h
      omega
  · have hcard := Finset.card_image_le (s := Finset.range (K + 1))
      (f := fun l : ℕ => (2 : ℝ) ^ l * P.Wr)
    rw [Finset.card_range] at hcard
    have hc : ((Finset.range (K + 1)).image (fun l : ℕ => (2 : ℝ) ^ l * P.Wr)).card ≤ K + 1 := hcard
    have hc' : (((Finset.range (K + 1)).image (fun l : ℕ => (2 : ℝ) ^ l * P.Wr)).card : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast hc
    have hK1 : (K : ℝ) < X + 1 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ X from by
        rw [hX]; apply div_nonneg _ hlog2.le
        exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      exact this
    have hXle : X ≤ (2 * m / Real.log 2) * Real.log (2 * (N : ℝ)) := by
      rw [hX]; apply le_of_eq; ring
    have : (2 * m / Real.log 2 + 2) * Real.log (2 * (N : ℝ)) = (2 * m / Real.log 2) * Real.log (2 * (N : ℝ)) + 2 * Real.log (2 * (N : ℝ)) := by ring
    have hLS : logScale N = Real.log (2 * (N : ℝ)) := rfl
    rw [hLS]
    nlinarith

end ChaosF.Proofs
