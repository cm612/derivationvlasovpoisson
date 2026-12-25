module

public import ChaosF.Section3.Proofs.MxBalA
public import ChaosF.Section3.WorkDefs
public import ChaosF.Section3.Proofs.CpPC
public import ChaosF.Section3.Proofs.CpCont

/-! # Part F, Section 3: sources, the family of sources, and auxiliary lemmas for the balance (FILE MxBalA2a, prefix `mx_`)

`mx_Src`: a finite family of sources (positions `X j`, velocities `V j`, derivatives `X' j`, `V' j`)
which are continuous on `[0, T]`, piecewise `C¹` off the finite jump set `J₀`.
`mx_fam S k τ X V u z`: the sum over the sources `j` still present at time `u` (`u < τ j`) of `k` at the
relative phase point `z - (X j u, V j u)`.
Derivative identities for `k` (partial derivatives as `fderiv k`), the formula for `Work.Ag` of the
family, and piecewise continuity (class `cp_PC`) of all the integrands used in the balance. -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- A finite family of sources on `[0, T]`, with jump set `J₀`. -/
structure mx_Src (T : ℝ) (S : Finset (Fin N)) (J₀ : Finset ℝ) (X V X' V' : Fin N → ℝ → Pos) : Prop where
  jumps : ∀ t ∈ J₀, t ∈ Icc 0 T
  cont : ∀ j ∈ S, ContinuousOn (X j) (Icc 0 T) ∧ ContinuousOn (V j) (Icc 0 T)
  piece : ∀ j ∈ S, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → Disjoint (Ioo a b) (J₀ : Set ℝ) →
    ContDiffOn ℝ 1 (X j) (Icc a b) ∧ ContDiffOn ℝ 1 (V j) (Icc a b)
  deriv : ∀ j ∈ S, ∀ u ∈ Ioo 0 T, u ∉ J₀ → HasDerivAt (X j) (X' j u) u ∧ HasDerivAt (V j) (V' j u) u

/-- The family of sources: `∑_{j : u < τ j} k (z - (X j u, V j u))`. -/
noncomputable def mx_fam (S : Finset (Fin N)) (k : Phase → ℝ) (τ : Fin N → ℝ) (X V : Fin N → ℝ → Pos)
    (u : ℝ) (z : Phase) : ℝ :=
  ∑ j ∈ S.filter (fun j => u < τ j), k (z.1 - X j u, z.2 - V j u)

/-- Partial derivative in the velocity variable, as a derivative of `k` on the phase space. -/
lemma mx_fd_snd {k : Phase → ℝ} (hk : Differentiable ℝ k) (a b w : Pos) :
    fderiv ℝ (fun v => k (a, v)) b w = fderiv ℝ k (a, b) (0, w) := by
  have h1 : HasFDerivAt (fun v : Pos => (a, v)) ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  have h2 := (hk (a, b)).hasFDerivAt.comp b h1
  rw [show (fun v => k (a, v)) = k ∘ (fun v : Pos => (a, v)) from rfl, h2.fderiv]
  simp

/-- Partial derivative in the position variable. -/
lemma mx_fd_fst {k : Phase → ℝ} (hk : Differentiable ℝ k) (a b w : Pos) :
    fderiv ℝ (fun x => k (x, b)) a w = fderiv ℝ k (a, b) (w, 0) := by
  have h1 : HasFDerivAt (fun x : Pos => (x, b)) ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
  have h2 := (hk (a, b)).hasFDerivAt.comp a h1
  rw [show (fun x => k (x, b)) = k ∘ (fun x : Pos => (x, b)) from rfl, h2.fderiv]
  simp

/-- Splitting a derivative of `k` into its position and velocity parts. -/
lemma mx_fd_split (k : Phase → ℝ) (p : Phase) (w₁ w₂ : Pos) :
    fderiv ℝ k p (w₁, w₂) = fderiv ℝ k p (w₁, 0) + fderiv ℝ k p (0, w₂) := by
  rw [← map_add]
  congr 1
  simp

/-- The derivative of the family in the velocity variable: `Work.Ag` of a sum over the present sources. -/
lemma mx_fam_Ag (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x v w : Pos) :
    Work.Ag (mx_fam S k τ X V) u x v w =
      ∑ j ∈ S.filter (fun j => u < τ j), fderiv ℝ k (x - X j u, v - V j u) (0, w) := by
  have hd : Differentiable ℝ k := hk.differentiable (by simp)
  unfold Work.Ag
  have hfun : (fun v' => mx_fam S k τ X V u (x, v')) =
      fun v' => ∑ j ∈ S.filter (fun j => u < τ j), k (x - X j u, v' - V j u) := rfl
  rw [hfun]
  have hs : HasFDerivAt (fun v' => ∑ j ∈ S.filter (fun j => u < τ j), k (x - X j u, v' - V j u))
      (∑ j ∈ S.filter (fun j => u < τ j),
        (fderiv ℝ k (x - X j u, v - V j u)).comp ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v := by
    refine HasFDerivAt.fun_sum (fun j _ => ?_)
    have h1 : HasFDerivAt (fun v' : Pos => (x - X j u, v' - V j u))
        ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) v :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id v).sub_const _)
    exact (hd _).hasFDerivAt.comp v h1
  have hsum : ∀ (t : Finset (Fin N)) (L : Fin N → (Pos →L[ℝ] ℝ)), (∑ j ∈ t, L j) w = ∑ j ∈ t, L j w :=
    fun t L => map_sum (ContinuousLinearMap.apply ℝ ℝ w) L t
  rw [hs.fderiv, hsum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp

/-- The velocity derivative of the family along a piecewise continuous path: `kA`-type maps. -/
lemma mx_cp_Dk {T : ℝ} {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) {p q : ℝ → Phase}
    (hp : cp_PC T p) (hq : cp_PC T q) : cp_PC T (fun u => fderiv ℝ k (p u) (q u)) := by
  have hc : Continuous (fun z : Phase × Phase => fderiv ℝ k z.1 z.2) :=
    ((hk.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  exact cp_PC_comp hc (cp_PC_pair hp hq)

/-- Position derivative of the family, piecewise continuous along a path. -/
lemma mx_cp_fdx {T : ℝ} {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) {a b w : ℝ → Pos}
    (ha : cp_PC T a) (hb : cp_PC T b) (hw : cp_PC T w) :
    cp_PC T (fun u => fderiv ℝ (fun x => k (x, b u)) (a u) (w u)) := by
  have hd : Differentiable ℝ k := hk.differentiable (by simp)
  have e : (fun u => fderiv ℝ (fun x => k (x, b u)) (a u) (w u)) =
      fun u => fderiv ℝ k (a u, b u) (w u, 0) := by
    funext u
    exact mx_fd_fst hd (a u) (b u) (w u)
  rw [e]
  exact mx_cp_Dk hk (cp_PC_pair ha hb) (cp_PC_pair hw (cp_PC_const (0 : Pos)))

/-- Velocity derivative of `k`, piecewise continuous along a path. -/
lemma mx_cp_kA {T : ℝ} {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) {a b w : ℝ → Pos}
    (ha : cp_PC T a) (hb : cp_PC T b) (hw : cp_PC T w) :
    cp_PC T (fun u => fderiv ℝ (fun v => k (a u, v)) (b u) (w u)) := by
  have hd : Differentiable ℝ k := hk.differentiable (by simp)
  have e : (fun u => fderiv ℝ (fun v => k (a u, v)) (b u) (w u)) =
      fun u => fderiv ℝ k (a u, b u) (0, w u) := by
    funext u
    exact mx_fd_snd hd (a u) (b u) (w u)
  rw [e]
  exact mx_cp_Dk hk (cp_PC_pair ha hb) (cp_PC_pair (cp_PC_const (0 : Pos)) hw)

/-- The velocity derivative of the family, piecewise continuous along a path. -/
lemma mx_cp_Ag {T : ℝ} (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (τ : Fin N → ℝ) (X V : Fin N → ℝ → Pos)
    (hX : ∀ j ∈ S, cp_PC T (X j)) (hV : ∀ j ∈ S, cp_PC T (V j))
    {x v w : ℝ → Pos} (hx : cp_PC T x) (hv : cp_PC T v) (hw : cp_PC T w) :
    cp_PC T (fun u => Work.Ag (mx_fam S k τ X V) u (x u) (v u) (w u)) := by
  have key : (fun u => Work.Ag (mx_fam S k τ X V) u (x u) (v u) (w u)) =
      fun u => ∑ j ∈ S, if u < τ j then fderiv ℝ k (x u - X j u, v u - V j u) (0, w u) else 0 := by
    funext u
    rw [mx_fam_Ag S k hk τ X V u (x u) (v u) (w u), Finset.sum_filter]
  rw [key]
  refine cp_PC_sum S (fun j u => if u < τ j then fderiv ℝ k (x u - X j u, v u - V j u) (0, w u) else 0)
    (fun j hj => cp_PC_ite_lt (τ j) ?_)
  exact mx_cp_Dk hk (cp_PC_pair (cp_PC_sub hx (hX j hj)) (cp_PC_sub hv (hV j hj)))
    (cp_PC_pair (cp_PC_const (0 : Pos)) hw)

/-- Finite sums over the sources present at time `u`. -/
lemma mx_cp_lt_sum {T : ℝ} {κ : Type*} {E : Type*} [NormedAddCommGroup E] (S : Finset κ) (τ : κ → ℝ)
    (g : κ → ℝ → E) (hg : ∀ j ∈ S, cp_PC T (g j)) :
    cp_PC T (fun u => ∑ j ∈ S.filter (fun j => u < τ j), g j u) := by
  have key : (fun u => ∑ j ∈ S.filter (fun j => u < τ j), g j u) =
      fun u => ∑ j ∈ S, if u < τ j then g j u else 0 := by
    funext u
    rw [Finset.sum_filter]
  rw [key]
  exact cp_PC_sum S (fun j u => if u < τ j then g j u else 0) (fun j hj => cp_PC_ite_lt (τ j) (hg j hj))

/-- Finite sums over the labels present at time `u`. -/
lemma mx_cp_mem_sum {T : ℝ} {ι : Type*} {E : Type*} [NormedAddCommGroup E] (A : Finset ι) (entry : ι → ℝ)
    (f : ι → ℝ → E) (hf : ∀ i ∈ A, cp_PC T (f i)) :
    cp_PC T (fun u => ∑ i ∈ A.filter (fun i => entry i ≤ u), f i u) := by
  have key : (fun u => ∑ i ∈ A.filter (fun i => entry i ≤ u), f i u) =
      fun u => ∑ i ∈ A, if entry i ≤ u then f i u else 0 := by
    funext u
    rw [Finset.sum_filter]
  rw [key]
  exact cp_PC_sum A (fun i u => if entry i ≤ u then f i u else 0)
    (fun i hi => cp_PC_ite_le (entry i) (hf i hi))

/-- `if e ≤ u ∧ p then f u else 0` for a fixed proposition `p`. -/
lemma mx_cp_ite_and {T : ℝ} (p : Prop) [Decidable p] {f : ℝ → ℝ} (e : ℝ) (hf : cp_PC T f) :
    cp_PC T (fun u => if e ≤ u ∧ p then f u else 0) := by
  by_cases hp : p
  · simpa [hp] using cp_PC_ite_le e hf
  · simpa [hp] using cp_PC_const (t := T) (0 : ℝ)

/-- Pairs `i < l` of labels present at time `u`. -/
lemma mx_cp_mem_pair {T : ℝ} {ι : Type*} [LinearOrder ι] (A : Finset ι) (entry : ι → ℝ)
    (G : ι → ι → ℝ → ℝ) (hG : ∀ i ∈ A, ∀ l ∈ A, cp_PC T (G i l)) :
    cp_PC T (fun u => ∑ i ∈ A.filter (fun i => entry i ≤ u),
      ∑ l ∈ (A.filter (fun i => entry i ≤ u)).filter (fun l => i < l), G i l u) := by
  have key : (fun u => ∑ i ∈ A.filter (fun i => entry i ≤ u),
      ∑ l ∈ (A.filter (fun i => entry i ≤ u)).filter (fun l => i < l), G i l u) =
      fun u => ∑ i ∈ A, if entry i ≤ u then ∑ l ∈ A, (if entry l ≤ u ∧ i < l then G i l u else 0) else 0 := by
    funext u
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : entry i ≤ u
    · simp only [h, if_true, Finset.filter_filter, Finset.sum_filter]
    · simp [h]
  have hinner : ∀ i ∈ A, cp_PC T (fun u => ∑ l ∈ A, (if entry l ≤ u ∧ i < l then G i l u else 0)) := by
    intro i hi
    refine cp_PC_sum A (fun l u => if entry l ≤ u ∧ i < l then G i l u else 0) (fun l hl => ?_)
    exact mx_cp_ite_and (i < l) (entry l) (hG i hi l hl)
  rw [key]
  exact cp_PC_sum A (fun i u => if entry i ≤ u then ∑ l ∈ A, (if entry l ≤ u ∧ i < l then G i l u else 0) else 0)
    (fun i hi => cp_PC_ite_le (entry i) (hinner i hi))

/-- The indicator that a label is absent from the present set. -/
lemma mx_cp_notmem {T : ℝ} {ι : Type*} [DecidableEq ι] (A : Finset ι) (entry : ι → ℝ) (l : ι) {f : ℝ → Pos}
    (hf : cp_PC T f) :
    cp_PC T (fun u => if l ∈ A.filter (fun i => entry i ≤ u) then 0 else f u) := by
  by_cases hl : l ∈ A
  · have key : (fun u => if l ∈ A.filter (fun i => entry i ≤ u) then (0 : Pos) else f u) =
        fun u => if u < entry l then f u else 0 := by
      funext u
      by_cases h : entry l ≤ u
      · have hm : l ∈ A.filter (fun i => entry i ≤ u) := Finset.mem_filter.2 ⟨hl, h⟩
        rw [if_pos hm, if_neg (not_lt.2 h)]
      · have hm : l ∉ A.filter (fun i => entry i ≤ u) := fun hm => h (Finset.mem_filter.1 hm).2
        rw [if_neg hm, if_pos (not_le.1 h)]
    rw [key]
    exact cp_PC_ite_lt (entry l) hf
  · have key : (fun u => if l ∈ A.filter (fun i => entry i ≤ u) then (0 : Pos) else f u) = f := by
      funext u
      rw [if_neg (fun hm => hl (Finset.mem_filter.1 hm).1)]
    rw [key]
    exact hf

/-- The absent-label sum of the Newton force on label `i`, piecewise continuous. -/
lemma mx_cp_acc {T : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (entry : ι → ℝ) (i : ι)
    {c : ι → ℝ → Pos} (hc : ∀ l, cp_PC T (c l)) :
    cp_PC T (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ A.filter (fun j => entry j ≤ u) ∧ l ≠ i), c l u) := by
  have key : (fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ A.filter (fun j => entry j ≤ u) ∧ l ≠ i), c l u) =
      fun u => ∑ l ∈ Finset.univ, (if l ≠ i then (if l ∈ A.filter (fun j => entry j ≤ u) then 0 else c l u) else 0) := by
    funext u
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases hli : l = i <;> by_cases hm : l ∈ A.filter (fun j => entry j ≤ u) <;> simp [hli, hm]
  rw [key]
  refine cp_PC_sum Finset.univ
    (fun l u => if l ≠ i then (if l ∈ A.filter (fun j => entry j ≤ u) then 0 else c l u) else 0) (fun l _ => ?_)
  by_cases hli : l ≠ i
  · simp only [if_pos hli]
    exact mx_cp_notmem A entry l (hc l)
  · simp only [if_neg hli]
    exact cp_PC_const (t := T) (0 : Pos)

/-- The derivative of a source with piecewise `C¹` motion and a finite break set is piecewise continuous. -/
lemma mx_cp_deriv {T : ℝ} {X X' : ℝ → Pos} {J₀ : Finset ℝ}
    (hp : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → Disjoint (Ioo a b) (J₀ : Set ℝ) → ContDiffOn ℝ 1 X (Icc a b))
    (hd : ∀ u ∈ Ioo 0 T, u ∉ J₀ → HasDerivAt X (X' u) u) : cp_PC T X' := by
  refine ⟨J₀, fun a b ha hab hb hdisj => ⟨derivWithin X (Icc a b), ?_, ?_⟩⟩
  · exact (hp a b ha hab hb hdisj).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  · intro u hu
    have hu0 : u ∈ Ioo 0 T := ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hb⟩
    have huJ : u ∉ J₀ := fun h => Set.disjoint_left.1 hdisj hu (Finset.mem_coe.2 h)
    have h1 := (hd u hu0 huJ).hasDerivWithinAt (s := Icc a b)
    exact (h1.derivWithin (uniqueDiffOn_Icc hab u (Ioo_subset_Icc_self hu))).symm

end Proofs

end ChaosF
