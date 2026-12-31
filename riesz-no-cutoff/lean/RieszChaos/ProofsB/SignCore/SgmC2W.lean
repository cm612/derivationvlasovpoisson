module

public import RieszChaos.ProofsB.SignCore.SgmInputs
public import RieszChaos.ProofsB.SignCore.Sgw1
public import RieszChaos.ProofsB.SignCore.Sgw5
public import RieszChaos.ProofsB.SignCore.Sgq8

/-! Copy of SgmC1 (weights), prefix sgmc2w_: the weights `sgmW` are `SgqWeight`s for large `N`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric

/-- Restriction of the parameters to a larger `N₁` (the identity on all fields). -/
def sgmc2w_restr {D : CutTrial} {r N₀ N₁ : ℕ} (h : N₀ ≤ N₁) (p : SgmPar D r N₁) :
    SgmPar D r N₀ where
  N := p.N
  hN := ⟨h.trans p.hN.1, p.hN.2⟩
  s := p.s
  hs := p.hs
  blocks := p.blocks
  disj := p.disj
  u := p.u
  hu := p.hu
  Z := p.Z

theorem sgmc2w_linkW_nonneg (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (s : ℝ) (Z : Config N)
    (i k : Fin N) : 0 ≤ G.linkWeight D.row N D.flow.Φ s Z i k := by
  have hH := G.linkH_nonneg D.row hN D.flow.Φ s Z i k
  have hH' := G.linkHPrime_nonneg D.row hN D.flow.Φ s Z i k
  have hD : 0 ≤ G.linkD D.row N := by
    unfold G.linkD
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  unfold G.linkWeight
  exact add_nonneg (add_nonneg hH (div_nonneg hH' hD)) (mul_nonneg hD hH)

theorem sgmc2w_link_nonneg {D : CutTrial} {N : ℕ} (hN : 1 ≤ N) (s κ : ℝ) (Z : Config N)
    (e : Sym2 (Fin N)) : 0 ≤ sgmLink D N s κ Z e := by
  induction e using Sym2.ind with
  | mk i j =>
    show 0 ≤ (N : ℝ) ^ κ * (G.linkWeight D.row N D.flow.Φ s Z i j
      + G.linkWeight D.row N D.flow.Φ s Z j i)
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (add_nonneg (sgmc2w_linkW_nonneg D hN s Z i j) (sgmc2w_linkW_nonneg D hN s Z j i))

open scoped Classical in
theorem sgmc2w_sgtW_nonneg {ι : Type} {N : ℕ} (lam : ι → Finset (Fin N))
    {w : Sym2 (Fin N) → ℝ} (hw : ∀ x, 0 ≤ w x) (e : Sym2 (ι ⊕ SgtOut lam)) :
    0 ≤ sgtW lam w e := by
  induction e using Sym2.ind with
  | mk a b =>
    show 0 ≤ (if a = b then (0 : ℝ) else ∑ p ∈ sgtPts lam a, ∑ q ∈ sgtPts lam b, w s(p, q))
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hw _

theorem sgmc2w_W0_nonneg {D : CutTrial} {r N₀ : ℕ} (κ : ℝ) (p : SgmPar D r N₀) (x : SgmX r)
    (e : Sym2 (Fin r ⊕ SgtOut (sgmLam p))) : 0 ≤ sgmW₀ κ p x e :=
  sgmc2w_sgtW_nonneg (sgmLam p) (fun f => sgmc2w_link_nonneg p.hN.2 p.s κ (sgmZ p x) f) e

theorem sgmc2w_an_nonneg {V : Type*} [Fintype V] {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e)
    (m : ℕ) (A : Finset V) : 0 ≤ sgwAn ω m A := by
  unfold sgwAn
  split_ifs with h
  · exact zero_le_one
  · exact Finset.sum_nonneg fun G _ => by
      split_ifs with h2
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_rfl

theorem sgmc2w_hull_inv_le (c N κ : ℝ) (hc : 0 ≤ c) (hle : c ≤ N ^ κ) (hpos : 0 < N ^ κ) :
    c * (N ^ κ)⁻¹ ≤ 1 := by
  calc c * (N ^ κ)⁻¹ ≤ N ^ κ * (N ^ κ)⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpos.le)
    _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- The weights `sgmW` are weights of the class `SgqWeight` on the parameters `N₁`,
and are at most `1` there, as soon as `N^κ` exceeds the constants of `sgw_small` and
`sgw_hull` (the threshold `T`). -/
theorem sgmc2w_weight {D : CutTrial} {r N₀ : ℕ} (κ : ℝ) (hκ : 0 < κ) (m : ℕ) (δ δ₀ : ℝ)
    (hI1 : ∀ p : SgmPar D r N₀, ∀ x ∈ sgmU δ δ₀ p,
      SgwEdge (sgmW₀ κ p x) ((p.N : ℝ) ^ (-κ))) :
    ∃ T : ℝ, ∀ N₁ : ℕ, N₀ ≤ N₁ → T ≤ (N₁ : ℝ) ^ κ →
      SgqWeight (sgmU (D := D) (r := r) (N₀ := N₁) δ δ₀)
        (fun (p : SgmPar D r N₁) E x => sgmW κ m p E x) ∧
      ∀ p : SgmPar D r N₁, ∀ x ∈ sgmU δ δ₀ p, ∀ E, sgmW κ m p E x ≤ 1 := by
  obtain ⟨Cs, hCs0, hCs⟩ := sgw_small m
  obtain ⟨K5, C5, hC5, hH⟩ := sgw_hull (Fin r) m
  obtain ⟨CK, hCK0, hCK⟩ := sgw_small K5
  refine ⟨max (max Cs (C5 * CK)) 1, fun N₁ hN₁ hT => ?_⟩
  -- the threshold holds for every parameter with `N ≥ N₁`
  have hTp : ∀ p : SgmPar D r N₁, max (max Cs (C5 * CK)) 1 ≤ (p.N : ℝ) ^ κ := fun p =>
    le_trans hT (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr p.hN.1) hκ.le)
  have hpos : ∀ p : SgmPar D r N₁, 0 < (p.N : ℝ) ^ κ := fun p =>
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (hTp p))
  have hrho : ∀ p : SgmPar D r N₁, (p.N : ℝ) ^ (-κ) = ((p.N : ℝ) ^ κ)⁻¹ :=
    fun p => Real.rpow_neg (Nat.cast_nonneg _) κ
  have hρ1 : ∀ p : SgmPar D r N₁, (p.N : ℝ) ^ (-κ) ≤ 1 := fun p => by
    rw [hrho p]
    exact inv_le_one_of_one_le₀ (le_trans (le_max_right _ _) (hTp p))
  have hE' : ∀ p : SgmPar D r N₁, ∀ x ∈ sgmU δ δ₀ p,
      SgwEdge (sgmW₀ κ p x) ((p.N : ℝ) ^ (-κ)) := fun p x hx => hI1 (sgmc2w_restr hN₁ p) x hx
  refine ⟨?_, ?_⟩
  · refine sgq_hull (fun p => isOpen_thickening)
      (w₀ := fun p E x => sgwBlock (sgmW₀ κ p x) m E) ?_ ?_
    · intro p E x
      unfold sgwBlock
      exact sgmc2w_an_nonneg (fun e => sgmc2w_W0_nonneg κ p x e) m _
    · intro p x hx E
      have hE := hE' p x hx
      by_cases hc : E.card ≤ 1
      · unfold sgwBlock sgwAn
        rw [if_pos (by simpa using hc)]
      · push_neg at hc
        unfold sgwBlock
        have hcard : 2 ≤ (E.map (Function.Embedding.inl (β := SgtOut (sgmLam p)))).card := by simp; omega
        have hb := hCs hE (hρ1 p) (E.map (Function.Embedding.inl (β := SgtOut (sgmLam p)))) hcard
        have hs : Cs ≤ (p.N : ℝ) ^ κ :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hTp p)
        calc sgwAn (sgmW₀ κ p x) m (E.map (Function.Embedding.inl (β := SgtOut (sgmLam p))))
            ≤ Cs * (p.N : ℝ) ^ (-κ) := hb
          _ = Cs * ((p.N : ℝ) ^ κ)⁻¹ := by rw [hrho p]
          _ ≤ 1 := sgmc2w_hull_inv_le Cs _ κ hCs0 hs (hpos p)
  · intro p x hx E
    have hE := hE' p x hx
    have hHp := hH (L := SgtOut (sgmLam p)) (ω := sgmW₀ κ p x)
      (fun e => ⟨sgmc2w_W0_nonneg κ p x e, hE.le_one e⟩) E
    show sgqHull (sgwBlock (sgmW₀ κ p x) m) E ≤ 1
    by_cases hc : E.card ≤ 1
    · have h1 : sgqHull (sgwBlock (sgmW₀ κ p x) m) E = 1 := by
        unfold sgqHull
        exact if_pos hc
      rw [h1]
    · push_neg at hc
      have hcard : 2 ≤ (E.map (Function.Embedding.inl (β := SgtOut (sgmLam p)))).card := by simp; omega
      have hb := hCK hE (hρ1 p) (E.map (Function.Embedding.inl (β := SgtOut (sgmLam p)))) hcard
      have hs : C5 * CK ≤ (p.N : ℝ) ^ κ :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hTp p)
      calc sgqHull (sgwBlock (sgmW₀ κ p x) m) E
          ≤ C5 * sgwBlock (sgmW₀ κ p x) K5 E := hHp
        _ ≤ C5 * (CK * (p.N : ℝ) ^ (-κ)) := by
            apply mul_le_mul_of_nonneg_left _ hC5
            unfold sgwBlock
            exact hb
        _ = (C5 * CK) * ((p.N : ℝ) ^ κ)⁻¹ := by rw [hrho p]; ring
        _ ≤ 1 := sgmc2w_hull_inv_le (C5 * CK) _ κ (mul_nonneg hC5 hCK0) hs (hpos p)

end RieszChaos.ProofsB
