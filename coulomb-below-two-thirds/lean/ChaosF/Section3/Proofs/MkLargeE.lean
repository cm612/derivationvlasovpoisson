module

public import ChaosF.Section3.Proofs.MkLargeB
public import ChaosF.Section3.Proofs.MkSmallA

/-! # Part F, Section 3: separated centres and the labels near a centre (FILE MkLargeE, prefix `mkl_`)

* `mkl_count`: the lattice points of mesh `V` within `m V` of a given point number at most `(2m+1)^6`.
* `mkl_sep`: a finite set of lattice centres has a subset, separated by more than `m V` in the sup of the two
  components, which is maximal, and every centre is within `m V` of it; so the number of centres is at most
  `(2m+1)^6` times the number of separated ones.
* `mkl_near_le`: the labels of `A` near a centre `c` (in the transported mark) are counted by the bumps `mkl_b`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The floor of a real within `m` of another real (in the units `V`) lies within `m` of its floor. -/
lemma mkl_floor_near {V : ℝ} (hV : 0 < V) (m : ℕ) {x y : ℝ} (h : |x - y| ≤ m * V) :
    ⌊y / V⌋ - (m : ℤ) ≤ ⌊x / V⌋ ∧ ⌊x / V⌋ ≤ ⌊y / V⌋ + (m : ℤ) := by
  have hab := abs_le.1 h
  have e1 : x / V ≤ y / V + m := by
    have : x ≤ y + m * V := by linarith [hab.2]
    have h2 : y / V + m = (y + m * V) / V := by field_simp
    rw [h2]; exact div_le_div_of_nonneg_right this hV.le
  have e2 : y / V ≤ x / V + m := by
    have : y ≤ x + m * V := by linarith [hab.1]
    have h2 : x / V + m = (x + m * V) / V := by field_simp
    rw [h2]; exact div_le_div_of_nonneg_right this hV.le
  have f1 := Int.floor_mono e1
  have f2 := Int.floor_mono e2
  rw [Int.floor_add_natCast] at f1 f2
  constructor <;> linarith

/-- Lattice centres of mesh `V` within `m V` of a fixed point: at most `(2m+1)^6` of them. -/
lemma mkl_count {V : ℝ} (hV : 0 < V) (m : ℕ) (𝒞 : Finset Phase) (hlat : ∀ c ∈ 𝒞, Sparse.IsLattice V c)
    (z : Phase) : (𝒞.filter (fun c => ‖z - c‖ ≤ m * V)).card ≤ (2 * m + 1) ^ 6 := by
  set φ : Phase → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun c => (fun i => ⌊c.1 i / V⌋, fun i => ⌊c.2 i / V⌋) with hφ
  set T : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
    (Fintype.piFinset fun i => Finset.Icc (⌊z.1 i / V⌋ - m) (⌊z.1 i / V⌋ + m)) ×ˢ
      (Fintype.piFinset fun i => Finset.Icc (⌊z.2 i / V⌋ - m) (⌊z.2 i / V⌋ + m)) with hT
  have hI : ∀ x : ℤ, (Finset.Icc (x - m) (x + m)).card = 2 * m + 1 := by
    intro x; rw [Int.card_Icc]; omega
  have hcardT : T.card = (2 * m + 1) ^ 6 := by
    rw [hT, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hmaps : ∀ c ∈ 𝒞.filter (fun c => ‖z - c‖ ≤ m * V), φ c ∈ T := by
    intro c hc
    rw [Finset.mem_filter] at hc
    simp only [hT, hφ, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro i
      exact mkl_floor_near hV m (mks_fst_bd hc.2)
    · intro i
      exact mkl_floor_near hV m (mks_snd_bd hc.2)
  have hinj : Set.InjOn φ ↑(𝒞.filter (fun c => ‖z - c‖ ≤ m * V)) := by
    intro c hc c' hc' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hc hc'
    obtain ⟨a, b, ha, hb⟩ := hlat c hc.1
    obtain ⟨a', b', ha', hb'⟩ := hlat c' hc'.1
    have h1 : (fun i => ⌊c.1 i / V⌋) = (fun i => ⌊c'.1 i / V⌋) := congrArg Prod.fst heq
    have h2 : (fun i => ⌊c.2 i / V⌋) = (fun i => ⌊c'.2 i / V⌋) := congrArg Prod.snd heq
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · calc c.1 i = V * ⌊c.1 i / V⌋ := mks_lat_floor hV ha i
        _ = V * ⌊c'.1 i / V⌋ := by rw [congrFun h1 i]
        _ = c'.1 i := (mks_lat_floor hV ha' i).symm
    · calc c.2 i = V * ⌊c.2 i / V⌋ := mks_lat_floor hV hb i
        _ = V * ⌊c'.2 i / V⌋ := by rw [congrFun h2 i]
        _ = c'.2 i := (mks_lat_floor hV hb' i).symm
  calc (𝒞.filter (fun c => ‖z - c‖ ≤ m * V)).card
      ≤ T.card := Finset.card_le_card_of_injOn φ
        (fun c hc => Finset.mem_coe.2 (hmaps c (Finset.mem_coe.1 hc))) hinj
    _ = (2 * m + 1) ^ 6 := hcardT

/-- **Separated centres (`mkl_sep`).** A finite set of lattice centres of mesh `V` has a subset whose distinct
elements are more than `m V` apart in the sup of the two components, such that the whole set is covered by the
`m V`-neighbourhoods of the subset: its cardinality is at most `(2m+1)^6` times that of the subset. -/
lemma mkl_sep {V : ℝ} (hV : 0 < V) (m : ℕ) (𝒞 : Finset Phase) (hlat : ∀ c ∈ 𝒞, Sparse.IsLattice V c) :
    ∃ 𝒞' ⊆ 𝒞, (∀ c ∈ 𝒞', ∀ c' ∈ 𝒞', c ≠ c' → (m : ℝ) * V < ‖c - c'‖) ∧
      (𝒞.card : ℝ) ≤ (2 * m + 1) ^ 6 * 𝒞'.card := by
  set S := (𝒞.powerset).filter (fun S => ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → (m : ℝ) * V < ‖c - c'‖) with hS
  have hne : (∅ : Finset Phase) ∈ S := by simp [hS]
  obtain ⟨𝒞', hmem, hmax⟩ := Finset.exists_max_image S Finset.card ⟨∅, hne⟩
  rw [hS, Finset.mem_filter, Finset.mem_powerset] at hmem
  obtain ⟨hsub, hsep⟩ := hmem
  have hmV : (0 : ℝ) ≤ m * V := by positivity
  have hcover : ∀ c ∈ 𝒞, ∃ c' ∈ 𝒞', ‖c' - c‖ ≤ m * V := by
    intro c hc
    by_contra hno
    push_neg at hno
    have hcn : c ∉ 𝒞' := by
      intro hcm
      have := hno c hcm
      rw [sub_self, norm_zero] at this
      linarith
    have hins : insert c 𝒞' ∈ S := by
      rw [hS, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hc hsub, ?_⟩
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [ha, norm_sub_rev]; exact hno b hb
      · rw [hb]; exact hno a ha
      · exact hsep a ha b hb hab
    have := hmax (insert c 𝒞') hins
    rw [Finset.card_insert_of_notMem hcn] at this
    omega
  have hsubset : 𝒞 ⊆ 𝒞'.biUnion (fun c' => 𝒞.filter (fun c => ‖c' - c‖ ≤ m * V)) := by
    intro c hc
    obtain ⟨c', hc', hd⟩ := hcover c hc
    exact Finset.mem_biUnion.2 ⟨c', hc', Finset.mem_filter.2 ⟨hc, hd⟩⟩
  have h2 : 𝒞.card ≤ (2 * m + 1) ^ 6 * 𝒞'.card := by
    calc 𝒞.card ≤ (𝒞'.biUnion (fun c' => 𝒞.filter (fun c => ‖c' - c‖ ≤ m * V))).card :=
          Finset.card_le_card hsubset
      _ ≤ ∑ c' ∈ 𝒞', (𝒞.filter (fun c => ‖c' - c‖ ≤ m * V)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c' ∈ 𝒞', (2 * m + 1) ^ 6 := Finset.sum_le_sum fun c' _ => mkl_count hV m 𝒞 hlat c'
      _ = (2 * m + 1) ^ 6 * 𝒞'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨𝒞', hsub, hsep, by exact_mod_cast h2⟩

/-- **The labels near a centre (`mkl_near_le`).** If `ρ Hf ≤ 5Λ` and `ρ ≤ 5U`, the labels of `A` whose transported
mark is within `ρ` of `c` are counted by the bumps `mkl_b` of the centre `(Hf c.1, c.2)` at the time `τ - a`. -/
lemma mkl_near_le {Hf a τ ρ Λ U : ℝ} (A : Finset (Fin N)) (c : Phase) (Z : Config N) (hHf : 0 < Hf)
    (hΛ : 0 < Λ) (hU : 0 < U) (hρΛ : ρ * Hf ≤ 5 * Λ) (hρU : ρ ≤ 5 * U) :
    ((Sparse.near A Hf a τ ρ c Z).card : ℝ) ≤ ∑ i ∈ A, mkl_b Λ U (Hf • c.1) c.2 (τ - a) (Z i) := by
  unfold Sparse.near
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · have hfst : ‖Hf⁻¹ • ((Z i).1 - (τ - a) • (Z i).2) - c.1‖ ≤ ρ := by
      have := norm_fst_le (Sparse.mark Hf a τ (Z i) - c)
      have e1 : (Sparse.mark Hf a τ (Z i) - c).1 = Hf⁻¹ • ((Z i).1 - (τ - a) • (Z i).2) - c.1 := rfl
      rw [e1] at this
      linarith
    have hsnd : ‖(Z i).2 - c.2‖ ≤ ρ := by
      have := norm_snd_le (Sparse.mark Hf a τ (Z i) - c)
      have e2 : (Sparse.mark Hf a τ (Z i) - c).2 = (Z i).2 - c.2 := rfl
      rw [e2] at this
      linarith
    have e : (Z i).1 - (τ - a) • (Z i).2 - Hf • c.1 = Hf • (Hf⁻¹ • ((Z i).1 - (τ - a) • (Z i).2) - c.1) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hHf.ne', one_smul]
    have h1 : ‖(Z i).1 - (τ - a) • (Z i).2 - Hf • c.1‖ ≤ 5 * Λ := by
      rw [e, norm_smul, Real.norm_of_nonneg hHf.le]
      nlinarith
    have h2 : ‖(Z i).2 - c.2‖ ≤ 5 * U := by linarith
    rw [mkl_b_one hΛ hU h1 h2]
  · exact (mkl_b_range _ _ _ _ _ _).1

end ChaosF.Proofs
