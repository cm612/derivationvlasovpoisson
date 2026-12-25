module

public import ChaosF.Section3.Proofs.CpPreC
public import ChaosF.Section3.Proofs.EncCountC
public import ChaosF.Section3.Proofs.CpPC

/-! # Part F, Section 3: integrability of the slab-sums of the signed estimate (FILE CpPreD, prefix `cp_`)

Lemma p1: the integrand `∑_{i∈S u} ∑_{l∈S u \ i} μ(|x_i - x_l|/ε) (Q_i(u) + s² (AA(u)/U + c₀))`
is interval integrable on `[0,t]`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Membership in the active set, as a sum over `A` of indicators of `entry ≤ u`. -/
lemma cp_mem_rw {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ) (t : ℝ) (K : Fin N → Fin N → ℝ) :
    ∑ i ∈ Sparse.members A entry t, ∑ l ∈ (Sparse.members A entry t).erase i, K i l =
      ∑ i ∈ A, if entry i ≤ t then ∑ l ∈ A, if entry l ≤ t then (if l ≠ i then K i l else 0) else 0
        else 0 := by
  unfold Sparse.members
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : entry i ≤ t
  · rw [if_pos hi, if_pos hi, ← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter]
  · rw [if_neg hi, if_neg hi]

/-- A double sum of `if entry ≤ u` truncations of piecewise continuous functions. -/
lemma cp_PC_members {t : ℝ} {N : ℕ} (A : Finset (Fin N)) (entry : Fin N → ℝ)
    (K : Fin N → Fin N → ℝ → ℝ) (hK : ∀ i l, cp_PC t (K i l)) :
    cp_PC t (fun u => ∑ i ∈ A, if entry i ≤ u then
      ∑ l ∈ A, if entry l ≤ u then (if l ≠ i then K i l u else 0) else 0 else 0) := by
  refine cp_PC_sum A _ (fun i _ => ?_)
  refine cp_PC_ite_le (entry i) (cp_PC_sum A _ (fun l _ => ?_))
  refine cp_PC_ite_le (entry l) ?_
  by_cases h : l ≠ i
  · have e : (fun u => if l ≠ i then K i l u else 0) = K i l := funext fun u => if_pos h
    rw [e]
    exact hK i l
  · have e : (fun u => if l ≠ i then K i l u else 0) = fun _ => 0 := funext fun u => if_neg h
    rw [e]
    exact cp_PC_const 0

/-- The velocity-transport term along a piecewise continuous trajectory is piecewise continuous. -/
lemma cp_PC_Qp {t ε s w : ℝ} (hε : 0 < ε) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X : ℕ → cp_Lat → ℝ → Pos) (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, Continuous (X m e))
    (x v : ℝ → Pos) (hx : ContinuousOn x (Icc 0 t)) (hv : ContinuousOn v (Icc 0 t)) :
    cp_PC t (fun u => cp_Qp ε s w M σ σ' a 𝒞 X u (x u) (v u)) := by
  have hterm : ∀ m ∈ M, cp_PC t (fun u => if u ∈ Ico (σ m) (σ' m) then s ^ 2 *
      ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e (x u) (v u) / (ε + ‖x u - X m e u‖) else 0) := by
    intro m hm
    refine cp_PC_ite_Ico _ _ (cp_PC_of_continuousOn ?_)
    refine ContinuousOn.mul continuousOn_const (continuousOn_finsetSum _ fun e he => ?_)
    refine ContinuousOn.div ?_ ?_ ?_
    · unfold cp_be
      refine mx_be_contDiff.continuous.comp_continuousOn ?_
      have hA : ContinuousOn (fun u => (u - σ m) • v u) (Icc 0 t) := by fun_prop
      have hB : ContinuousOn (fun u => x u - (u - σ m) • v u) (Icc 0 t) := by fun_prop
      have h1 : ContinuousOn (fun u => (a m * w)⁻¹ • (x u - (u - σ m) • v u)) (Icc 0 t) := by
        fun_prop
      have h2 : ContinuousOn (fun u => w⁻¹ • v u) (Icc 0 t) := by fun_prop
      exact (h1.prodMk h2).sub continuousOn_const
    · exact continuousOn_const.add ((hx.sub ((hX m hm e he).continuousOn)).norm)
    · intro u _
      have := norm_nonneg (x u - X m e u)
      intro h0
      linarith
  have heq : (fun u => cp_Qp ε s w M σ σ' a 𝒞 X u (x u) (v u)) =
      fun u => ∑ m ∈ M, if u ∈ Ico (σ m) (σ' m) then s ^ 2 *
        ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e (x u) (v u) / (ε + ‖x u - X m e u‖) else 0 := by
    funext u
    unfold cp_Qp
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : u ∈ Ico (σ m) (σ' m) <;> simp [h]
  rw [heq]
  exact cp_PC_sum M (fun m u => if u ∈ Ico (σ m) (σ' m) then s ^ 2 *
        ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e (x u) (v u) / (ε + ‖x u - X m e u‖) else 0)
    (fun m hm => hterm m hm)

/-- (p1) Integrability of the pair integrand on `[0,t]`: the slab-indicators of the active sums are
of the form `if e ≤ u ∧ u < q then h u else 0` with `h` continuous on `[0,t]` (`ec_ite_Ico`). -/
theorem cp_p1 (N : ℕ) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (ε U w s t c0 : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ) (𝒞 : ℕ → Finset cp_Lat)
    (X V : ℕ → cp_Lat → ℝ → Pos)
    (hS : cp_Slabs ε U w M σ σ' a) (ht : 0 ≤ t) (hσ : ∀ m ∈ M, 0 ≤ σ m ∧ σ' m ≤ t)
    (hX : ∀ m ∈ M, ∀ e ∈ 𝒞 m, Continuous (X m e) ∧ Continuous (V m e))
    (hγ : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 t) ∧
      ContinuousOn (fun u => (γ u i).2) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i,
        Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) * (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
          s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0))) volume 0 t := by
  have hε : 0 < ε := hS.pos.1
  have hQ : ∀ i, cp_PC t (fun u => cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2) := fun i =>
    cp_PC_Qp hε M σ σ' a 𝒞 X (fun m hm e he => (hX m hm e he).1) (fun u => (γ u i).1)
      (fun u => (γ u i).2) (hγ i).1 (hγ i).2
  have hAA : cp_PC t (fun u => ∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) := by
    simp only [Finset.sum_filter]
    exact cp_PC_sum M (fun m u => if u ∈ Ico (σ m) (σ' m) then (a m)⁻¹ else 0)
      (fun m _ => cp_PC_ite_Ico (σ m) (σ' m) (cp_PC_const _))
  have hR : cp_PC t (fun u => s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0)) :=
    cp_PC_mul (cp_PC_const _) (cp_PC_add (cp_PC_comp (Φ := fun z : ℝ => z / U)
      (continuous_id.div_const U) hAA) (cp_PC_const _))
  have hμ : ∀ i l, cp_PC t (fun u => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)) := by
    intro i l
    refine cp_PC_of_continuousOn ?_
    have hpos : ∀ u, 0 < 1 + ‖(γ u i).1 - (γ u l).1‖ / ε := fun u => by
      have := div_nonneg (norm_nonneg ((γ u i).1 - (γ u l).1)) hε.le
      linarith
    show ContinuousOn (fun u => (1 + ‖(γ u i).1 - (γ u l).1‖ / ε)⁻¹) (Icc 0 t)
    refine ContinuousOn.inv₀ ?_ fun u _ => (hpos u).ne'
    exact continuousOn_const.add ((((hγ i).1.sub (hγ l).1).norm).div_const ε)
  have hK : ∀ i l, cp_PC t (fun u => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) * (cp_Qp ε s w M σ σ' a 𝒞 X u
      (γ u i).1 (γ u i).2 + s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0))) :=
    fun i l => cp_PC_mul (hμ i l) (cp_PC_add (hQ i) hR)
  have key : cp_PC t (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).erase i,
        Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) * (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
          s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0))) := by
    have hfun : (fun u => ∑ i ∈ Sparse.members A entry u,
        ∑ l ∈ (Sparse.members A entry u).erase i,
          Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) * (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
            s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0))) =
        fun u => ∑ i ∈ A, if entry i ≤ u then
          ∑ l ∈ A, if entry l ≤ u then (if l ≠ i then
            Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) * (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
              s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0))
            else 0) else 0 else 0 :=
      funext fun u => cp_mem_rw A entry u (fun i l => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) *
        (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
          s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0)))
    rw [hfun]
    exact cp_PC_members A entry (fun i l u => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) *
      (cp_Qp ε s w M σ σ' a 𝒞 X u (γ u i).1 (γ u i).2 +
        s ^ 2 * ((∑ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), (a m)⁻¹) / U + c0))) hK
  exact cp_PC.intervalIntegrable_of key (le_refl 0) ht (le_refl t)

end ChaosF.Proofs
