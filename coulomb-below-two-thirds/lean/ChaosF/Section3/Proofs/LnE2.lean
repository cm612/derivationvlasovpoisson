module

public import ChaosF.Section3.Proofs.LnA2
public import ChaosF.Section3.Proofs.LnB2
public import ChaosF.Section3.Proofs.LnT
public import ChaosF.Section3.Proofs.LnP
public import ChaosF.Section3.SparseDefs

/-! # Part F, Section 3: the functional `𝒢` of the local line action (prefix `g_`, file LnE2)

For `Z : Config N` at time `t`, `𝒢 = Σ_{i∈A} Σ_{j∈A.erase i} χ_i χ_j ⟪T(x_i - x_j), v_i - v_j⟫`, the
weights `χ = la_chi 1` transported freely (`LnB`). Its derivative along a system is
`Σ_{i≠j} χ_iχ_j ⟪DT w, w⟫ + 2 Σ_{i≠j} χ_j ⟪B_j(z_i), α_i⟫` (`g_deriv`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

/-- The acceleration of the label `i` on the system: `q ∑_{j≠i} K_ε(x_i - x_j) + f_i`. -/
noncomputable def g_acc (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos)
    (t : ℝ) (i : Fin N) : Pos :=
  charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ t i).1 - (γ t j).1) + f t i

/-- The functional `𝒢(t)` (ordered pairs of `A`). -/
noncomputable def g_G (ε H V a : ℝ) (c : Phase) (A : Finset (Fin N)) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, la_chi 1 H V a c t (Z i) * la_chi 1 H V a c t (Z j) *
    inner ℝ (la_T ε ((Z i).1 - (Z j).1)) ((Z i).2 - (Z j).2)

/-- The pair term `p(u) q(u) ⟪T(X u), W u⟫`: its derivative. -/
lemma g_pair_deriv {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} {X W : ℝ → Pos} {β X' : Pos} {p q : ℝ → ℝ}
    {p' q' : ℝ} {s : ℝ} (hXs : X s ≠ 0)
    (hX : HasDerivWithinAt X X' S s) (hW : HasDerivWithinAt W β S s)
    (hp : HasDerivWithinAt p p' S s) (hq : HasDerivWithinAt q q' S s) :
    HasDerivWithinAt (fun u => p u * q u * inner ℝ (la_T ε (X u)) (W u))
      ((p' * q s + p s * q') * inner ℝ (la_T ε (X s)) (W s)
        + p s * q s * (inner ℝ (la_T ε (X s)) β + inner ℝ (la_DT ε (X s) X') (W s))) S s := by
  have hT : HasDerivWithinAt (fun u => la_T ε (X u)) (la_DT ε (X s) X') S s :=
    (la_hasFDerivAt_T hε hXs).hasFDerivWithinAt.comp_hasDerivWithinAt s hX (mapsTo_univ _ _)
  have hI := hT.inner ℝ hW
  exact (hp.mul hq).mul hI

lemma la_T_neg (ε : ℝ) (x : Pos) : la_T ε (-x) = -la_T ε x := by
  unfold la_T
  rw [norm_neg, smul_neg]

/-- The vector `B_j(z) = χ(z) T(x - x_j) + ⟪T(x - x_j), v - v_j⟫ ∇χ(z)` of the text, for `z = (x,v)`
and the partner `zj`. -/
noncomputable def g_B (ε H V a : ℝ) (c : Phase) (t : ℝ) (z zj : Phase) : Pos :=
  la_chi 1 H V a c t z • la_T ε (z.1 - zj.1)
    + inner ℝ (la_T ε (z.1 - zj.1)) (z.2 - zj.2) • la_grad 1 H V a c t z

/-- The algebraic identity behind `g_deriv`: the derivative of one ordered pair term. -/
lemma g_pair_identity (ε H V a : ℝ) (c : Phase) (t : ℝ) (zi zj : Phase) (αi αj : Pos) :
    (inner ℝ (la_grad 1 H V a c t zi) αi * la_chi 1 H V a c t zj
        + la_chi 1 H V a c t zi * inner ℝ (la_grad 1 H V a c t zj) αj)
        * inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)
      + la_chi 1 H V a c t zi * la_chi 1 H V a c t zj
        * (inner ℝ (la_T ε (zi.1 - zj.1)) αi - inner ℝ (la_T ε (zi.1 - zj.1)) αj)
    = la_chi 1 H V a c t zj * inner ℝ (g_B ε H V a c t zi zj) αi
      + la_chi 1 H V a c t zi * inner ℝ (g_B ε H V a c t zj zi) αj := by
  unfold g_B
  have e : zj.1 - zi.1 = -(zi.1 - zj.1) := by abel
  have e2 : zj.2 - zi.2 = -(zi.2 - zj.2) := by abel
  rw [e, e2, la_T_neg]
  simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, neg_neg]
  ring

/-- The derivative of one ordered pair term along a system: `DT`-term plus the two acceleration terms. -/
lemma g_term_deriv {ε H V a : ℝ} (hε : 0 < ε) (hH : H ≠ 0) (hV : V ≠ 0) (c : Phase) {S : Set ℝ}
    {γ : ℝ → Config N} {i j : Fin N} {s : ℝ} {αi αj : Pos} (hne : (γ s i).1 - (γ s j).1 ≠ 0)
    (hxi : HasDerivWithinAt (fun u => (γ u i).1) (γ s i).2 S s) (hvi : HasDerivWithinAt (fun u => (γ u i).2) αi S s)
    (hxj : HasDerivWithinAt (fun u => (γ u j).1) (γ s j).2 S s) (hvj : HasDerivWithinAt (fun u => (γ u j).2) αj S s) :
    HasDerivWithinAt (fun u => la_chi 1 H V a c u (γ u i) * la_chi 1 H V a c u (γ u j)
        * inner ℝ (la_T ε ((γ u i).1 - (γ u j).1)) ((γ u i).2 - (γ u j).2))
      (la_chi 1 H V a c s (γ s i) * la_chi 1 H V a c s (γ s j)
          * inner ℝ (la_DT ε ((γ s i).1 - (γ s j).1) ((γ s i).2 - (γ s j).2)) ((γ s i).2 - (γ s j).2)
        + la_chi 1 H V a c s (γ s j) * inner ℝ (g_B ε H V a c s (γ s i) (γ s j)) αi
        + la_chi 1 H V a c s (γ s i) * inner ℝ (g_B ε H V a c s (γ s j) (γ s i)) αj) S s := by
  have hX : HasDerivWithinAt (fun u => (γ u i).1 - (γ u j).1) ((γ s i).2 - (γ s j).2) S s := hxi.sub hxj
  have hW : HasDerivWithinAt (fun u => (γ u i).2 - (γ u j).2) (αi - αj) S s := hvi.sub hvj
  have hpi := la_chi_hasDeriv (α := fun _ => αi) 1 H V a c hH hV hxi hvi
  have hqj := la_chi_hasDeriv (α := fun _ => αj) 1 H V a c hH hV hxj hvj
  have key := g_pair_deriv hε hne hX hW hpi hqj
  convert key using 1
  have hid := g_pair_identity ε H V a c s (γ s i) (γ s j) αi αj
  simp only [inner_sub_right, Prod.mk.eta] at hid ⊢
  linear_combination (-1 : ℝ) * hid

lemma g_swap_sum {M : Type*} [AddCommMonoid M] (F : Fin N → Fin N → M) (A : Finset (Fin N)) :
    ∑ i ∈ A, ∑ j ∈ A.erase i, F j i = ∑ i ∈ A, ∑ j ∈ A.erase i, F i j := by
  rw [Finset.sum_comm' (t' := A) (s' := fun y => A.erase y)
    (by intro x y; simp only [Finset.mem_erase]; aesop)]

/-- The derivative `𝒢'` of `𝒢`: `Σ_{i≠j} χ_iχ_j ⟪DT w, w⟫ + 2 Σ_{i≠j} χ_j ⟪B_j(z_i), α_i⟫`. -/
noncomputable def g_Gp (ζ : ℝ → ℝ) (ε H V a : ℝ) (c : Phase) (A : Finset (Fin N)) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) (t : ℝ) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A.erase i, (la_chi 1 H V a c t (γ t i) * la_chi 1 H V a c t (γ t j)
      * inner ℝ (la_DT ε ((γ t i).1 - (γ t j).1) ((γ t i).2 - (γ t j).2)) ((γ t i).2 - (γ t j).2)
    + 2 * (la_chi 1 H V a c t (γ t j) * inner ℝ (g_B ε H V a c t (γ t i) (γ t j)) (g_acc ζ ε A γ f t i)))

/-- `𝒢` is differentiable along a system, with derivative `𝒢'`. -/
theorem g_deriv {ζ : ℝ → ℝ} {ε H V a : ℝ} (hε : 0 < ε) (hH : H ≠ 0) (hV : V ≠ 0) (c : Phase)
    (A : Finset (Fin N)) {t₁ t₂ : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hs : IsSystem ζ ε A t₁ t₂ γ f) {s : ℝ} (hs' : s ∈ Icc t₁ t₂) :
    HasDerivWithinAt (fun u => g_G ε H V a c A u (γ u)) (g_Gp ζ ε H V a c A γ f s) (Icc t₁ t₂) s := by
  have hD : HasDerivWithinAt (fun u => ∑ i ∈ A, ∑ j ∈ A.erase i, la_chi 1 H V a c u (γ u i)
        * la_chi 1 H V a c u (γ u j) * inner ℝ (la_T ε ((γ u i).1 - (γ u j).1)) ((γ u i).2 - (γ u j).2))
      (∑ i ∈ A, ∑ j ∈ A.erase i, (la_chi 1 H V a c s (γ s i) * la_chi 1 H V a c s (γ s j)
          * inner ℝ (la_DT ε ((γ s i).1 - (γ s j).1) ((γ s i).2 - (γ s j).2)) ((γ s i).2 - (γ s j).2)
        + la_chi 1 H V a c s (γ s j) * inner ℝ (g_B ε H V a c s (γ s i) (γ s j)) (g_acc ζ ε A γ f s i)
        + la_chi 1 H V a c s (γ s i) * inner ℝ (g_B ε H V a c s (γ s j) (γ s i)) (g_acc ζ ε A γ f s j)))
      (Icc t₁ t₂) s := by
    apply HasDerivWithinAt.fun_sum
    intro i hi
    apply HasDerivWithinAt.fun_sum
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
    have hne : (γ s i).1 - (γ s j).1 ≠ 0 :=
      sub_ne_zero.2 (hs.distinct s hs' i hi j (Finset.mem_of_mem_erase hj) hij)
    exact g_term_deriv hε hH hV c hne (hs.position i hi s hs') (hs.velocity i hi s hs')
      (hs.position j (Finset.mem_of_mem_erase hj) s hs') (hs.velocity j (Finset.mem_of_mem_erase hj) s hs')
  refine (show (fun u => g_G ε H V a c A u (γ u)) = _ from rfl) ▸ hD.congr_deriv ?_
  unfold g_Gp
  set F : Fin N → Fin N → ℝ := fun i j => la_chi 1 H V a c s (γ s j)
    * inner ℝ (g_B ε H V a c s (γ s i) (γ s j)) (g_acc ζ ε A γ f s i) with hF
  have hsw := g_swap_sum F A
  have e1 : ∀ i ∈ A, ∀ j ∈ A.erase i,
      (la_chi 1 H V a c s (γ s i) * la_chi 1 H V a c s (γ s j)
          * inner ℝ (la_DT ε ((γ s i).1 - (γ s j).1) ((γ s i).2 - (γ s j).2)) ((γ s i).2 - (γ s j).2)
        + la_chi 1 H V a c s (γ s j) * inner ℝ (g_B ε H V a c s (γ s i) (γ s j)) (g_acc ζ ε A γ f s i)
        + la_chi 1 H V a c s (γ s i) * inner ℝ (g_B ε H V a c s (γ s j) (γ s i)) (g_acc ζ ε A γ f s j))
      = (la_chi 1 H V a c s (γ s i) * la_chi 1 H V a c s (γ s j)
          * inner ℝ (la_DT ε ((γ s i).1 - (γ s j).1) ((γ s i).2 - (γ s j).2)) ((γ s i).2 - (γ s j).2)
        + (F i j + F j i)) := by
    intro i _ j _
    simp only [hF]
    ring
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => e1 i hi j hj]
  simp only [Finset.sum_add_distrib, two_mul]
  rw [hsw]

end ChaosF.Proofs
