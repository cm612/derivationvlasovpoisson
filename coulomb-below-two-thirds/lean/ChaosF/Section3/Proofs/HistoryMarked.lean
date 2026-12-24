module

public import ChaosF.Section3.Proofs.HistoryClosed

/-! # Part F, Section 3: finiteness and closedness for the marking causes (FILE 3, part 2)

The lattice points of a fixed mesh `V` in a bounded ball are finite, and the sizes `V = 2^l W_r` with the constraint of
`IsSize` have bounded exponent. Each datum `(l_V, n', S, c)` of a marking witness gives a set of times which is closed
on `[0, tf]`; the witness sets are finite unions of these. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

section Finite

lemma floor_mem_Icc' {V x c r : ℝ} (hV : 0 < V) (h : |x - c| ≤ r) :
    ⌊(x - r) / V⌋ ≤ ⌊c / V⌋ ∧ ⌊c / V⌋ ≤ ⌊(x + r) / V⌋ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hV.le),
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hV.le)⟩

lemma finite_lattice_ball {V : ℝ} (hV : 0 < V) (x : Phase) (r : ℝ) :
    {c : Phase | Sparse.IsLattice V c ∧ ‖x - c‖ ≤ r}.Finite := by
  let ψ : Phase → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun c => ((fun i => ⌊c.1 i / V⌋), (fun i => ⌊c.2 i / V⌋))
  have hbox : (({g : Fin 3 → ℤ | ∀ i, g i ∈ Set.Icc ⌊(x.1 i - r) / V⌋ ⌊(x.1 i + r) / V⌋} : Set (Fin 3 → ℤ)) ×ˢ
      ({g : Fin 3 → ℤ | ∀ i, g i ∈ Set.Icc ⌊(x.2 i - r) / V⌋ ⌊(x.2 i + r) / V⌋} : Set (Fin 3 → ℤ))).Finite :=
    Set.Finite.prod (Set.Finite.pi' fun i => Set.finite_Icc _ _) (Set.Finite.pi' fun i => Set.finite_Icc _ _)
  refine Set.Finite.of_finite_image (f := ψ) (hbox.subset ?_) ?_
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, b, ha, hb⟩ := hc.1
    have hn : ‖x - c‖ ≤ r := hc.2
    have hb1 : ∀ i, |x.1 i - c.1 i| ≤ r := fun i => by
      have h1 : ‖(x.1 - c.1) i‖ ≤ ‖x.1 - c.1‖ := PiLp.norm_apply_le _ i
      have h2 : ‖x.1 - c.1‖ ≤ ‖x - c‖ := norm_fst_le (x - c)
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
      linarith [hn]
    have hb2 : ∀ i, |x.2 i - c.2 i| ≤ r := fun i => by
      have h1 : ‖(x.2 - c.2) i‖ ≤ ‖x.2 - c.2‖ := PiLp.norm_apply_le _ i
      have h2 : ‖x.2 - c.2‖ ≤ ‖x - c‖ := norm_snd_le (x - c)
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
      linarith [hn]
    exact ⟨fun i => floor_mem_Icc' hV (hb1 i), fun i => floor_mem_Icc' hV (hb2 i)⟩
  · rintro c ⟨hc1, _⟩ c' ⟨hc1', _⟩ h
    obtain ⟨a, b, ha, hb⟩ := hc1
    obtain ⟨a', b', ha', hb'⟩ := hc1'

    have h1 : (fun i => ⌊c.1 i / V⌋) = (fun i => ⌊c'.1 i / V⌋) := congrArg Prod.fst h
    have h2 : (fun i => ⌊c.2 i / V⌋) = (fun i => ⌊c'.2 i / V⌋) := congrArg Prod.snd h
    have e1 : ∀ i, c.1 i = V * ⌊c.1 i / V⌋ := fun i => by
      have : ⌊c.1 i / V⌋ = a i := by
        rw [ha i, mul_div_cancel_left₀ _ hV.ne', Int.floor_intCast]
      rw [this, ha i]
    have e2 : ∀ i, c.2 i = V * ⌊c.2 i / V⌋ := fun i => by
      have : ⌊c.2 i / V⌋ = b i := by
        rw [hb i, mul_div_cancel_left₀ _ hV.ne', Int.floor_intCast]
      rw [this, hb i]
    have e1' : ∀ i, c'.1 i = V * ⌊c'.1 i / V⌋ := fun i => by
      have : ⌊c'.1 i / V⌋ = a' i := by
        rw [ha' i, mul_div_cancel_left₀ _ hV.ne', Int.floor_intCast]
      rw [this, ha' i]
    have e2' : ∀ i, c'.2 i = V * ⌊c'.2 i / V⌋ := fun i => by
      have : ⌊c'.2 i / V⌋ = b' i := by
        rw [hb' i, mul_div_cancel_left₀ _ hV.ne', Int.floor_intCast]
      rw [this, hb' i]
    have k1 : ∀ i, c.1 i = c'.1 i := fun i => by
      rw [e1 i, e1' i, congrFun h1 i]
    have k2 : ∀ i, c.2 i = c'.2 i := fun i => by
      rw [e2 i, e2' i, congrFun h2 i]
    refine Prod.ext ?_ ?_
    · ext i; exact k1 i
    · ext i; exact k2 i

lemma sizes_levels (P : Sparse.Params) (N : ℕ) (hW : 0 < P.Wr) :
    ∃ L : ℕ, ∀ V : ℝ, P.IsSize N V → ∃ l ≤ L, V = 2 ^ l * P.Wr := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (P.Rmax N / P.Wr) (by norm_num : (1 : ℝ) < 2)
  refine ⟨L, fun V hV => ?_⟩
  obtain ⟨l, rfl, hl⟩ := hV
  refine ⟨l, ?_, rfl⟩
  rcases hl with h0 | h1
  · omega
  · have h2 : (2 : ℝ) ^ (l - 1) < P.Rmax N / P.Wr := (lt_div_iff₀ hW).2 (by linarith)
    have h3 : (2 : ℝ) ^ (l - 1) < 2 ^ L := h2.trans hL
    have h4 : l - 1 < L := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega

end Finite

section Positivity

lemma sc_pos (N : ℕ) (hN : 2 ≤ N) (e : ℝ) : 0 < sc e N :=
  Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) e

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma par_H_pos (D : Block N) (hN : 2 ≤ N) : 0 < D.par.H := by
  unfold Block.par params; exact sc_pos N hN _

lemma par_Wr_pos (D : Block N) (hN : 2 ≤ N) : 0 < D.par.Wr := by
  unfold Block.par params; exact sc_pos N hN _

lemma par_R1_pos (D : Block N) (hN : 2 ≤ N) : 0 < D.par.R1 N := by
  unfold Sparse.Params.R1
  unfold Block.par params
  exact mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _) (sc_pos N hN _)

lemma par_HV_pos (D : Block N) (hN : 2 ≤ N) {V : ℝ} (hV : 0 < V) : 0 < D.par.HV N V := by
  unfold Sparse.Params.HV
  exact mul_pos (par_H_pos D hN) (lt_min one_pos (div_pos (par_R1_pos D hN) hV))

lemma cont_mark {Hh : ℝ} (a : ℝ) {K : Set ℝ} {z : ℝ → Phase} (hz : ContinuousOn z K) :
    ContinuousOn (fun u => Sparse.mark Hh a u (z u)) K := by
  unfold Sparse.mark
  have h1 : ContinuousOn (fun u => (z u).1 - (u - a) • (z u).2) K :=
    (continuous_fst.comp_continuousOn hz).sub
      (ContinuousOn.smul (continuousOn_id.sub continuousOn_const) (continuous_snd.comp_continuousOn hz))
  have h2 : ContinuousOn (fun u => Hh⁻¹ • ((z u).1 - (u - a) • (z u).2)) K :=
    ContinuousOn.smul (continuousOn_const : ContinuousOn (fun _ : ℝ => Hh⁻¹) K) h1
  exact ContinuousOn.prodMk h2 (continuous_snd.comp_continuousOn hz)

lemma isClosed_const_prop (p : Prop) : IsClosed {_u : ℝ | p} := by
  by_cases h : p <;> simp [h]

lemma isClosed_imp_const {p : Prop} {q : ℝ → Prop} (hq : IsClosed {u | q u}) : IsClosed {u | p → q u} := by
  by_cases h : p
  · simpa [h] using hq
  · simp [h]

end Positivity

section Current

variable {N : ℕ}

lemma closed_current (D : Block N) (H : Entries N) (n : ℕ) : IsClosed {u : ℝ | H.Current D n u} := by
  have e : {u : ℝ | H.Current D n u} = ({_u : ℝ | n ≤ H.len} ∩ {u | 0 ≤ u}) ∩ ({u | u ≤ D.tf} ∩
      ((⋂ i : ℕ, {u | i < n → H.time i ≤ u}) ∩ {u | n < H.len → u ≤ H.time n})) := by
    ext u
    simp only [Entries.Current, mem_setOf_eq, mem_inter_iff, mem_iInter]
    tauto
  rw [e]
  refine (((isClosed_const_prop _).inter (isClosed_le continuous_const continuous_id)).inter
    ((isClosed_le continuous_id continuous_const).inter ((isClosed_iInter fun i =>
      isClosed_imp_const (p := i < n) (isClosed_le continuous_const continuous_id)).inter
      (isClosed_imp_const (p := n < H.len) (isClosed_le continuous_id continuous_const)))))

end Current

section Marked

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma cont_gamma (D : Block N) (hD : D.Physical T pad f) (i : Fin N) :
    ContinuousOn (fun u => D.γ u i) (Icc 0 D.tf) :=
  ContinuousOn.prodMk (phys_gamma D hD i) (phys_vel D hD i)

lemma closed_datum (D : Block N) (hD : D.Physical T pad f) (H : Entries N) (n : ℕ)
    (S : Finset (Fin N)) (Hh a ρ : ℝ) (c : Phase) :
    IsClosed {u : ℝ | u ∈ Icc 0 D.tf ∧ H.Current D n u ∧
      ∀ i ∈ S, ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ} := by
  have hcur : IsClosed {u : ℝ | H.Current D n u} := closed_current D H n
  have hterm : ∀ i ∈ S, IsClosed (Icc 0 D.tf ∩ {u : ℝ | ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ}) := by
    intro i _
    have hf : ContinuousOn (fun u => ‖Sparse.mark Hh a u (D.γ u i) - c‖) (Icc 0 D.tf) :=
      ((cont_mark a (cont_gamma D hD i)).sub continuousOn_const).norm
    exact hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have e : {u : ℝ | u ∈ Icc 0 D.tf ∧ H.Current D n u ∧
      ∀ i ∈ S, ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ}
      = (Icc 0 D.tf ∩ {u | H.Current D n u}) ∩
        ⋂ i ∈ S, (Icc 0 D.tf ∩ {u : ℝ | ‖Sparse.mark Hh a u (D.γ u i) - c‖ ≤ ρ}) := by
    ext u
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, fun i hi => ⟨h1, h3 i hi⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun i hi => (h3 i hi).2⟩
  rw [e]
  exact (isClosed_Icc.inter hcur).inter (isClosed_biInter hterm)

/-- The witness condition of `Marked` without the bound `u' ≤ u`. -/
def Wit (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) (u : ℝ) : Prop :=
  ∃ n' ≤ n, H.Current D n' u ∧ ∃ V c, D.par.IsSize N V ∧ Sparse.IsLattice V c ∧
    ((V ≤ D.par.R1 N ∧ D.par.crowd N V ≤ ((Sparse.near (H.before D n') D.par.H 0 u (10 * V) c (D.γ u)).card : ℝ) ∧
        ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V) ∨
      (D.par.R1 N / logScale N ^ 5 < V ∧ ∃ l : ℕ,
        u ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∧
        D.par.crowd N V ≤ ((Sparse.near (H.before D n') (D.par.HV N V) ((l : ℝ) * D.par.HV N V) u
          (Sparse.bigRadius N V) c (D.γ u)).card : ℝ) ∧
        ‖Sparse.mark (D.par.HV N V) ((l : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V))

lemma marked_iff (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) (u : ℝ) :
    H.Marked D n u j ↔ ∃ u' ≤ u, Wit D H n j u' := by
  constructor
  · rintro ⟨n', hn', u', hu', hc, hw⟩
    exact ⟨u', hu', n', hn', hc, hw⟩
  · rintro ⟨u', hu', n', hn', hc, hw⟩
    exact ⟨n', hn', u', hu', hc, hw⟩

lemma finite_Lset {h t : ℝ} (hh : 0 < h) : {l : ℕ | (l : ℝ) * h ≤ t}.Finite := by
  refine (Finset.range (⌊t / h⌋₊ + 1)).finite_toSet.subset ?_
  intro l hl
  have h1 := Nat.le_floor ((le_div_iff₀ hh).2 hl)
  rw [Finset.mem_coe, Finset.mem_range]
  omega

/-- The sizes `2^l W_r`. -/
def sizeSet (P : Sparse.Params) (L : ℕ) : Set ℝ := (fun l : ℕ => (2 : ℝ) ^ l * P.Wr) '' Set.Iic L

lemma sizeSet_finite (P : Sparse.Params) (L : ℕ) : (sizeSet P L).Finite :=
  (Set.finite_Iic L).image _

lemma sizeSet_pos (P : Sparse.Params) (hW : 0 < P.Wr) (L : ℕ) {V : ℝ} (hV : V ∈ sizeSet P L) : 0 < V := by
  obtain ⟨l, _, rfl⟩ := hV
  exact mul_pos (pow_pos (by norm_num) _) hW

/-- Index data of the first family: the constant conditions of the first branch. -/
def Idx1 (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) :
    Set ((ℕ × Finset (Fin N)) × (ℝ × Phase)) :=
  {x | x.1.1 ≤ n ∧ x.1.2 ⊆ H.before D x.1.1 ∧ D.par.IsSize N x.2.1 ∧ x.2.1 ≤ D.par.R1 N ∧
    Sparse.IsLattice x.2.1 x.2.2 ∧ D.par.crowd N x.2.1 ≤ (x.1.2.card : ℝ) ∧
    ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - x.2.2‖ ≤ 10000 * x.2.1}

/-- Index data of the second family: the constant conditions of the second branch. -/
def Idx2 (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) :
    Set ((ℕ × Finset (Fin N)) × (ℝ × ℕ × Phase)) :=
  {x | x.1.1 ≤ n ∧ x.1.2 ⊆ H.before D x.1.1 ∧ D.par.IsSize N x.2.1 ∧
    D.par.R1 N / logScale N ^ 5 < x.2.1 ∧ Sparse.IsLattice x.2.1 x.2.2.2 ∧
    (x.2.2.1 : ℝ) * D.par.HV N x.2.1 ≤ D.tf ∧ D.par.crowd N x.2.1 ≤ (x.1.2.card : ℝ) ∧
    ‖Sparse.mark (D.par.HV N x.2.1) ((x.2.2.1 : ℝ) * D.par.HV N x.2.1) 0 (D.γ 0 j) - x.2.2.2‖
      ≤ 10000 * logScale N ^ 2 * x.2.1}

/-- The times at which the first family witnesses the marking. -/
def C1 (D : Block N) (H : Entries N) (x : (ℕ × Finset (Fin N)) × (ℝ × Phase)) : Set ℝ :=
  {u : ℝ | u ∈ Icc 0 D.tf ∧ H.Current D x.1.1 u ∧
    ∀ i ∈ x.1.2, ‖Sparse.mark D.par.H 0 u (D.γ u i) - x.2.2‖ ≤ 10 * x.2.1}

/-- The times at which the second family witnesses the marking. -/
def C2 (D : Block N) (H : Entries N) (x : (ℕ × Finset (Fin N)) × (ℝ × ℕ × Phase)) : Set ℝ :=
  {u : ℝ | (u ∈ Icc 0 D.tf ∧ H.Current D x.1.1 u ∧
    ∀ i ∈ x.1.2, ‖Sparse.mark (D.par.HV N x.2.1) ((x.2.2.1 : ℝ) * D.par.HV N x.2.1) u (D.γ u i) - x.2.2.2‖
      ≤ Sparse.bigRadius N x.2.1) ∧
    u ∈ Icc ((x.2.2.1 : ℝ) * D.par.HV N x.2.1) ((x.2.2.1 : ℝ) * D.par.HV N x.2.1 + D.par.HV N x.2.1)}

def T1 (D : Block N) (j : Fin N) (L : ℕ) : Set (ℝ × Phase) :=
  ⋃ V ∈ sizeSet D.par L, (fun c : Phase => (V, c)) ''
    {c : Phase | Sparse.IsLattice V c ∧ ‖Sparse.mark D.par.H 0 0 (D.γ 0 j) - c‖ ≤ 10000 * V}

def T2 (D : Block N) (j : Fin N) (L : ℕ) : Set (ℝ × ℕ × Phase) :=
  ⋃ V ∈ sizeSet D.par L, ⋃ l ∈ {l : ℕ | (l : ℝ) * D.par.HV N V ≤ D.tf},
    (fun c : Phase => (V, l, c)) ''
      {c : Phase | Sparse.IsLattice V c ∧
        ‖Sparse.mark (D.par.HV N V) ((l : ℝ) * D.par.HV N V) 0 (D.γ 0 j) - c‖ ≤ 10000 * logScale N ^ 2 * V}

lemma T1_finite (D : Block N) (hN : 2 ≤ N) (L : ℕ) (j : Fin N) : (T1 D j L).Finite :=
  Set.Finite.biUnion (sizeSet_finite D.par L) fun V hV =>
    (finite_lattice_ball (sizeSet_pos D.par (par_Wr_pos D hN) L hV) _ _).image _

lemma T2_finite (D : Block N) (hN : 2 ≤ N) (L : ℕ) (j : Fin N) : (T2 D j L).Finite :=
  Set.Finite.biUnion (sizeSet_finite D.par L) fun V hV =>
    Set.Finite.biUnion (finite_Lset (par_HV_pos D hN (sizeSet_pos D.par (par_Wr_pos D hN) L hV))) fun l _ =>
      (finite_lattice_ball (sizeSet_pos D.par (par_Wr_pos D hN) L hV) _ _).image _

lemma Idx1_finite (D : Block N) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    (Idx1 D H n j).Finite := by
  obtain ⟨L, hL⟩ := sizes_levels D.par N (par_Wr_pos D hN)
  refine (((Set.finite_Iic n).prod (Set.finite_univ (α := Finset (Fin N)))).prod (T1_finite D hN L j)).subset ?_
  rintro ⟨⟨n', S⟩, V, c⟩ hx
  simp only [Idx1, Set.mem_setOf_eq] at hx
  obtain ⟨hn, _, hsz, _, hlat, _, hdist⟩ := hx
  obtain ⟨l, hl, hV⟩ := hL V hsz
  exact ⟨⟨hn, Set.mem_univ _⟩, Set.mem_iUnion₂.2 ⟨V, ⟨l, hl, hV.symm⟩, ⟨c, ⟨hlat, hdist⟩, rfl⟩⟩⟩

lemma Idx2_finite (D : Block N) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    (Idx2 D H n j).Finite := by
  obtain ⟨L, hL⟩ := sizes_levels D.par N (par_Wr_pos D hN)
  refine (((Set.finite_Iic n).prod (Set.finite_univ (α := Finset (Fin N)))).prod (T2_finite D hN L j)).subset ?_
  rintro ⟨⟨n', S⟩, V, l, c⟩ hx
  simp only [Idx2, Set.mem_setOf_eq] at hx
  obtain ⟨hn, _, hsz, _, hlat, hlt, _, hdist⟩ := hx
  obtain ⟨l0, hl0, hV⟩ := hL V hsz
  exact ⟨⟨hn, Set.mem_univ _⟩, Set.mem_iUnion₂.2 ⟨V, ⟨l0, hl0, hV.symm⟩,
    Set.mem_iUnion₂.2 ⟨l, hlt, ⟨c, ⟨hlat, hdist⟩, rfl⟩⟩⟩⟩

lemma closed_C1 (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (x : (ℕ × Finset (Fin N)) × (ℝ × Phase)) : IsClosed (C1 D H x) :=
  closed_datum D hD H x.1.1 x.1.2 D.par.H 0 (10 * x.2.1) x.2.2

lemma closed_C2 (D : Block N) (hD : D.Physical T pad f) (H : Entries N)
    (x : (ℕ × Finset (Fin N)) × (ℝ × ℕ × Phase)) : IsClosed (C2 D H x) :=
  (closed_datum D hD H x.1.1 x.1.2 (D.par.HV N x.2.1) ((x.2.2.1 : ℝ) * D.par.HV N x.2.1)
    (Sparse.bigRadius N x.2.1) x.2.2.2).inter isClosed_Icc

lemma wit_iff_union (D : Block N) (H : Entries N) (n : ℕ) (j : Fin N) (u : ℝ) :
    Wit D H n j u ↔ u ∈ (⋃ x ∈ Idx1 D H n j, C1 D H x) ∪ ⋃ x ∈ Idx2 D H n j, C2 D H x := by
  constructor
  · rintro ⟨n', hn', hc, V, c, hsz, hlat, hb⟩
    have huI : u ∈ Icc 0 D.tf := ⟨hc.2.1, hc.2.2.1⟩
    rcases hb with ⟨hR1, hcr, hdist⟩ | ⟨hbig, l, hint, hcr, hdist⟩
    · let S := (H.before D n').filter (fun i => ‖Sparse.mark D.par.H 0 u (D.γ u i) - c‖ ≤ 10 * V)
      have hx : ((n', S), (V, c)) ∈ Idx1 D H n j :=
        ⟨hn', Finset.filter_subset _ _, hsz, hR1, hlat, hcr, hdist⟩
      refine Set.mem_union_left _ (Set.mem_iUnion₂.2 ⟨((n', S), (V, c)), hx, ?_⟩)
      exact ⟨huI, hc, fun i hi => (Finset.mem_filter.1 hi).2⟩
    · let S := (H.before D n').filter (fun i =>
        ‖Sparse.mark (D.par.HV N V) ((l : ℝ) * D.par.HV N V) u (D.γ u i) - c‖ ≤ Sparse.bigRadius N V)
      have hl : (l : ℝ) * D.par.HV N V ≤ D.tf := hint.1.trans huI.2
      have hx : ((n', S), (V, l, c)) ∈ Idx2 D H n j :=
        ⟨hn', Finset.filter_subset _ _, hsz, hbig, hlat, hl, hcr, hdist⟩
      refine Set.mem_union_right _ (Set.mem_iUnion₂.2 ⟨((n', S), (V, l, c)), hx, ?_⟩)
      exact ⟨⟨huI, hc, fun i hi => (Finset.mem_filter.1 hi).2⟩, hint⟩
  · intro hu
    rcases hu with hu | hu
    · obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨hI, hc, hall⟩ := hux
      simp only [Idx1, Set.mem_setOf_eq] at hx
      obtain ⟨hn, hsub, hsz, hR1, hlat, hcr, hdist⟩ := hx
      have hsub' : x.1.2 ⊆ Sparse.near (H.before D x.1.1) D.par.H 0 u (10 * x.2.1) x.2.2 (D.γ u) :=
        fun i hi => Finset.mem_filter.2 ⟨hsub hi, hall i hi⟩
      exact ⟨x.1.1, hn, hc, x.2.1, x.2.2, hsz, hlat,
        Or.inl ⟨hR1, hcr.trans (Nat.cast_le.2 (Finset.card_le_card hsub')), hdist⟩⟩
    · obtain ⟨x, hx, hux⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨⟨_, hc, hall⟩, hint⟩ := hux
      simp only [Idx2, Set.mem_setOf_eq] at hx
      obtain ⟨hn, hsub, hsz, hbig, hlat, _, hcr, hdist⟩ := hx
      have hsub' : x.1.2 ⊆ Sparse.near (H.before D x.1.1) (D.par.HV N x.2.1)
          ((x.2.2.1 : ℝ) * D.par.HV N x.2.1) u (Sparse.bigRadius N x.2.1) x.2.2.2 (D.γ u) :=
        fun i hi => Finset.mem_filter.2 ⟨hsub hi, hall i hi⟩
      exact ⟨x.1.1, hn, hc, x.2.1, x.2.2.2, hsz, hlat,
        Or.inr ⟨hbig, x.2.2.1, hint, hcr.trans (Nat.cast_le.2 (Finset.card_le_card hsub')), hdist⟩⟩

lemma closed_U (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    IsClosed ((⋃ x ∈ Idx1 D H n j, C1 D H x) ∪ ⋃ x ∈ Idx2 D H n j, C2 D H x) :=
  ((Idx1_finite D hN H n j).isClosed_biUnion fun x _ => closed_C1 D hD H x).union
    ((Idx2_finite D hN H n j).isClosed_biUnion fun x _ => closed_C2 D hD H x)

lemma closed_marked (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N) (n : ℕ) (j : Fin N) :
    IsClosed (Icc 0 D.tf ∩ {u | H.Marked D n u j}) := by
  set U := (⋃ x ∈ Idx1 D H n j, C1 D H x) ∪ ⋃ x ∈ Idx2 D H n j, C2 D H x with hUdef
  have hU : IsClosed U := closed_U D hD hN H n j
  have hnn : ∀ u, u ∈ U → 0 ≤ u := by
    intro u hu
    obtain ⟨n', _, hc, _⟩ := (wit_iff_union D H n j u).2 hu
    exact hc.2.1
  have e1 : ∀ u, H.Marked D n u j ↔ ∃ u' ≤ u, u' ∈ U := fun u =>
    (marked_iff D H n j u).trans (exists_congr fun u' => and_congr_right fun _ => wit_iff_union D H n j u')
  by_cases hne : U.Nonempty
  · have hbdd : BddBelow U := ⟨0, fun u hu => hnn u hu⟩
    have hm : sInf U ∈ U := hU.csInf_mem hne hbdd
    have e : Icc 0 D.tf ∩ {u | H.Marked D n u j} = Icc 0 D.tf ∩ Ici (sInf U) := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_Ici]
      constructor
      · rintro ⟨hI, hM⟩
        obtain ⟨u', hu', hU'⟩ := (e1 u).1 hM
        exact ⟨hI, (csInf_le hbdd hU').trans hu'⟩
      · rintro ⟨hI, hmu⟩
        exact ⟨hI, (e1 u).2 ⟨sInf U, hmu, hm⟩⟩
    rw [e]
    exact isClosed_Icc.inter isClosed_Ici
  · have e : Icc 0 D.tf ∩ {u | H.Marked D n u j} = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ hM
      obtain ⟨u', _, hU'⟩ := (e1 u).1 hM
      exact hne ⟨u', hU'⟩
    rw [e]
    exact isClosed_empty

end Marked

end ChaosF.Proofs
