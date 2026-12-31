module

public import RieszChaos.ProofsB.SignCore.SgmC3Seed
public import RieszChaos.ProofsB.SignCore.SgmC3Pt
public import RieszChaos.ProofsB.SignCore.SgaEndpoint

/-! # Kinds of the edges of a forest and the products over the seed

Each edge of a forest is a potential, a visit or a link. The value of an edge
does not depend on the orientation of the edge, and the product over the seed is explicit. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The potential of an edge of the seed, as a function of the relative position. -/
noncomputable def sgmc3_S (D : CutTrial) (N : ℕ) : Pos → ℝ≥0∞ :=
  fun y => ENNReal.ofReal |predictionPotential D.α D.χ D.row N y|

open scoped Classical in
/-- The kind of an edge: the potential of a block, the visit of a triple, else a link. -/
noncomputable def sgmc3_kind (D : CutTrial) {r : ℕ} (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (x : Sym2 (Fin N)) : SgtKind :=
  if h : ∃ e, x = s(sgaLeft (blocks e), sgaRight (blocks e)) then
    SgtKind.potential (u h.choose) (sgmc3_S D N)
  else if ∃ e, (blocks e).isTriple = true ∧ x = s(sgaLeft (blocks e), sgmc3_third (blocks e)) then
    SgtKind.visit
  else SgtKind.link

theorem sgmc3_kind_cases (D : CutTrial) {r : ℕ} (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (x : Sym2 (Fin N)) :
    sgmc3_kind D blocks u x = .visit ∨ sgmc3_kind D blocks u x = .link ∨
      ∃ t, sgmc3_kind D blocks u x = .potential t (sgmc3_S D N) := by
  classical
  unfold sgmc3_kind
  split_ifs with h1 h2
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem sgmc3_sgtVal_swap (D : CutTrial) (n : ℕ) (s : ℝ) (p q : Fin N) (Z : Config N)
    (κ : SgtKind)
    (hκ : κ = .visit ∨ κ = .link ∨ ∃ t, κ = .potential t (sgmc3_S D N)) :
    sgtVal D n N s p q Z κ = sgtVal D n N s q p Z κ := by
  rcases hκ with rfl | rfl | ⟨t, rfl⟩
  · show ENNReal.ofReal (switchS D.row N (Z p) (Z q)) =
      ENNReal.ofReal (switchS D.row N (Z q) (Z p))
    rw [cut_triple_switch_symm]
  · show ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z p q) =
      ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z q p)
    rw [sgmc3_linkWeight_swap]
  · show sgmc3_S D N (cut_tree_position D n N s p q t Z) =
      sgmc3_S D N (cut_tree_position D n N s q p t Z)
    unfold sgmc3_S
    rw [sgmc3_tree_swap D n N s q p t Z, sgmc3_predictionPotential_neg]

/-- The value of an edge of a forest, as a function of the unordered edge. -/
noncomputable def sgmc3_val (D : CutTrial) (n : ℕ) (s : ℝ) {r : ℕ}
    (blocks : Fin r → SignBlock N) (u : Fin r → ℝ) (Z : Config N) (x : Sym2 (Fin N)) : ℝ≥0∞ :=
  Sym2.lift ⟨fun p q => sgtVal D n N s p q Z (sgmc3_kind D blocks u s(p, q)), fun p q => by
    show sgtVal D n N s p q Z (sgmc3_kind D blocks u s(p, q)) =
      sgtVal D n N s q p Z (sgmc3_kind D blocks u s(q, p))
    rw [Sym2.eq_swap]
    exact sgmc3_sgtVal_swap D n s p q Z _ (sgmc3_kind_cases D blocks u s(q, p))⟩ x

theorem sgmc3_val_mk (D : CutTrial) (n : ℕ) (s : ℝ) {r : ℕ} (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) (p q : Fin N) :
    sgmc3_val D n s blocks u Z s(p, q) = sgtVal D n N s p q Z (sgmc3_kind D blocks u s(p, q)) :=
  rfl

/-! ## Facts about one block -/

theorem sgmc3_third_mem (B : SignBlock N) (hB : B.isTriple = true) :
    sgmc3_third B ∈ B.indices := by
  cases B with
  | pair => simp [SignBlock.isTriple] at hB
  | triple i j k _ _ _ _ => simp [sgmc3_third, SignBlock.indices]

theorem sgmc3_third_ne_right (B : SignBlock N) (hB : B.isTriple = true) :
    sgmc3_third B ≠ sgaRight B := by
  cases B with
  | pair => simp [SignBlock.isTriple] at hB
  | triple i j k _ _ hjk _ => exact Ne.symm hjk

theorem sgmc3_left_ne_right (B : SignBlock N) : sgaLeft B ≠ sgaRight B := by
  cases B with
  | pair i j hij => exact hij
  | triple i j k hij _ _ _ => exact hij

theorem sgmc3_pot_mem (B : SignBlock N) : s(sgaLeft B, sgaRight B) ∈ sgmc3_blockEdges B := by
  classical
  cases B with
  | pair i j _ => simp [sgmc3_blockEdges, sgaLeft, sgaRight]
  | triple i j k _ _ _ _ => simp [sgmc3_blockEdges, sgaLeft, sgaRight]

theorem sgmc3_vis_mem (B : SignBlock N) (hB : B.isTriple = true) :
    s(sgaLeft B, sgmc3_third B) ∈ sgmc3_blockEdges B := by
  classical
  cases B with
  | pair => simp [SignBlock.isTriple] at hB
  | triple i j k _ _ _ _ => simp [sgmc3_blockEdges, sgaLeft, sgmc3_third]

/-- Two blocks sharing a label are equal. -/
theorem sgmc3_block_eq {r : ℕ} {blocks : Fin r → SignBlock N} (hd : SignBlocksDisjoint blocks)
    {e e' : Fin r} {p : Fin N} (hp : p ∈ (blocks e).indices) (hp' : p ∈ (blocks e').indices) :
    e = e' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hd hne) hp hp'

theorem sgmc3_pot_unique {r : ℕ} {blocks : Fin r → SignBlock N} (hd : SignBlocksDisjoint blocks)
    {e e' : Fin r}
    (h : s(sgaLeft (blocks e), sgaRight (blocks e)) = s(sgaLeft (blocks e'), sgaRight (blocks e'))) :
    e = e' := by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact sgmc3_block_eq (p := sgaLeft (blocks e)) hd (sgaLeft_mem _)
      (by rw [h1]; exact sgaLeft_mem _)
  · exact sgmc3_block_eq (p := sgaLeft (blocks e)) hd (sgaLeft_mem _)
      (by rw [h1]; exact sgaRight_mem _)

theorem sgmc3_kind_pot {r : ℕ} (D : CutTrial) (blocks : Fin r → SignBlock N) (u : Fin r → ℝ)
    (hd : SignBlocksDisjoint blocks) (e : Fin r) :
    sgmc3_kind D blocks u s(sgaLeft (blocks e), sgaRight (blocks e)) =
      SgtKind.potential (u e) (sgmc3_S D N) := by
  classical
  have hex : ∃ e', s(sgaLeft (blocks e), sgaRight (blocks e)) =
      s(sgaLeft (blocks e'), sgaRight (blocks e')) := ⟨e, rfl⟩
  have hch : hex.choose = e := (sgmc3_pot_unique hd hex.choose_spec).symm
  unfold sgmc3_kind
  rw [dif_pos hex, hch]

theorem sgmc3_kind_vis {r : ℕ} (D : CutTrial) (blocks : Fin r → SignBlock N) (u : Fin r → ℝ)
    (hd : SignBlocksDisjoint blocks) (e : Fin r) (hB : (blocks e).isTriple = true) :
    sgmc3_kind D blocks u s(sgaLeft (blocks e), sgmc3_third (blocks e)) = SgtKind.visit := by
  classical
  have hnot : ¬ ∃ e', s(sgaLeft (blocks e), sgmc3_third (blocks e)) =
      s(sgaLeft (blocks e'), sgaRight (blocks e')) := by
    rintro ⟨e', h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hee : e = e' := sgmc3_block_eq (p := sgaLeft (blocks e)) hd (sgaLeft_mem _)
        (by rw [h1]; exact sgaLeft_mem _)
      subst hee
      exact sgmc3_third_ne_right (blocks e) hB h2
    · have hee : e = e' := sgmc3_block_eq (p := sgmc3_third (blocks e)) hd
        (sgmc3_third_mem _ hB) (by rw [h2]; exact sgaLeft_mem _)
      subst hee
      exact sgmc3_left_ne_right (blocks e) h1
  unfold sgmc3_kind
  rw [dif_neg hnot, if_pos ⟨e, hB, rfl⟩]

theorem sgmc3_kind_link {r : ℕ} (D : CutTrial) (blocks : Fin r → SignBlock N) (u : Fin r → ℝ)
    {x : Sym2 (Fin N)} (hx : x ∉ sgmc3_seed blocks) : sgmc3_kind D blocks u x = SgtKind.link := by
  classical
  have hpot : ¬ ∃ e, x = s(sgaLeft (blocks e), sgaRight (blocks e)) := by
    rintro ⟨e, rfl⟩
    exact hx (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, sgmc3_pot_mem (blocks e)⟩)
  have hvis : ¬ ∃ e, (blocks e).isTriple = true ∧ x = s(sgaLeft (blocks e), sgmc3_third (blocks e)) := by
    rintro ⟨e, hB, rfl⟩
    exact hx (Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, sgmc3_vis_mem (blocks e) hB⟩)
  unfold sgmc3_kind
  rw [dif_neg hpot, if_neg hvis]

/-! ## Values of the edges -/

theorem sgmc3_val_pot {r : ℕ} (D : CutTrial) (n : ℕ) (s : ℝ) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) (hd : SignBlocksDisjoint blocks) (e : Fin r) :
    sgmc3_val D n s blocks u Z s(sgaLeft (blocks e), sgaRight (blocks e)) =
      ENNReal.ofReal |predictionPotential D.α D.χ D.row N
        (cut_tree_position D n N s (sgaLeft (blocks e)) (sgaRight (blocks e)) (u e) Z)| := by
  rw [sgmc3_val_mk, sgmc3_kind_pot D blocks u hd e]
  rfl

theorem sgmc3_val_vis {r : ℕ} (D : CutTrial) (n : ℕ) (s : ℝ) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) (hd : SignBlocksDisjoint blocks) (e : Fin r)
    (hB : (blocks e).isTriple = true) :
    sgmc3_val D n s blocks u Z s(sgaLeft (blocks e), sgmc3_third (blocks e)) =
      ENNReal.ofReal (switchS D.row N (Z (sgaLeft (blocks e))) (Z (sgmc3_third (blocks e)))) := by
  rw [sgmc3_val_mk, sgmc3_kind_vis D blocks u hd e hB]
  rfl

theorem sgmc3_val_link {r : ℕ} (D : CutTrial) (n : ℕ) (s : ℝ) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) (p q : Fin N) (hx : s(p, q) ∉ sgmc3_seed blocks) :
    sgmc3_val D n s blocks u Z s(p, q) =
      ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z p q) := by
  rw [sgmc3_val_mk, sgmc3_kind_link D blocks u hx]
  rfl

/-- The product over the edges of one block. -/
theorem sgmc3_blockEdges_prod (B : SignBlock N) (f : Sym2 (Fin N) → ℝ≥0∞) :
    ∏ x ∈ sgmc3_blockEdges B, f x =
      f s(sgaLeft B, sgaRight B) * (if B.isTriple then f s(sgaLeft B, sgmc3_third B) else 1) := by
  classical
  cases B with
  | pair i j hij =>
    rw [show sgmc3_blockEdges (SignBlock.pair i j hij) = {s(i, j)} from rfl, Finset.prod_singleton]
    simp [SignBlock.isTriple, sgaLeft, sgaRight]
  | triple i j k hij hik hjk Θ =>
    have hne : s(i, j) ∉ ({s(i, k)} : Finset (Sym2 (Fin N))) := by
      rw [Finset.mem_singleton]
      intro h
      rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hjk h2
      · exact hik h1
    rw [show sgmc3_blockEdges (SignBlock.triple i j k hij hik hjk Θ) = {s(i, j), s(i, k)} from rfl,
      Finset.prod_insert hne, Finset.prod_singleton]
    simp [SignBlock.isTriple, sgaLeft, sgaRight, sgmc3_third]

end RieszChaos.ProofsB
