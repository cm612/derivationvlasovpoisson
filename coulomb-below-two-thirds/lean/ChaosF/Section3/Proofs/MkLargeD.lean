module

public import ChaosF.Section3.Proofs.MkLargeC

/-! # Part F, Section 3: the large-centre estimates, the family balance (FILE MkLargeD, prefix `mkl_`)

* `mkl_int_pointwise`: at a time `u`, the sum over the active centres of the balance integrands with the internal
  acceleration of a label is the inner product of that acceleration with the gradient of the bump sum.
* `mkl_int_pairs`: the internal part summed over the labels is the pair form of `Work.pairs`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The internal velocity balance at a time: the bump sum's gradient paired with the internal force of a label. -/
lemma mkl_int_pointwise {ζ : ℝ → ℝ} {ε Λ U : ℝ} {n : ℕ} (A : Finset (Fin N)) (γ : ℝ → Config N)
    (c : Fin n → Phase) (τ : Fin n → ℝ) (u : ℝ) (i : Fin N) :
    ∑ α, (if u ∈ Iio (τ α) then mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1) (fun s => (γ s i).2)
        (mkl_int ζ ε (A.erase i) γ i) u else 0) =
      inner ℝ (mkl_int ζ ε (A.erase i) γ i u)
        (gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u ((γ u i).1, v)) (γ u i).2) := by
  rw [vlc_inner_grad]
  have hfun : (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u ((γ u i).1, v)) =
      fun v => ∑ α ∈ Finset.univ.filter (fun α => u < τ α), mkl_b Λ U (c α).1 (c α).2 u ((γ u i).1, v) := by
    funext v
    exact mkl_bumps_eq c τ u _ v
  rw [hfun, mkl_fderiv_sum (fun α => (c α).1) (fun α => (c α).2) _ (γ u i).1 u (γ u i).2]
  have e : ∑ α, (if u ∈ Iio (τ α) then mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1) (fun s => (γ s i).2)
        (mkl_int ζ ε (A.erase i) γ i) u else 0) =
      ∑ α ∈ Finset.univ.filter (fun α => u < τ α), mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1)
        (fun s => (γ s i).2) (mkl_int ζ ε (A.erase i) γ i) u := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun α _ => by simp only [Set.mem_Iio])
  rw [e]
  exact Finset.sum_congr rfl (fun α _ => (mkl_fderiv_b Λ U (c α).1 (c α).2 (γ u i).1 u (γ u i).2
    (mkl_int ζ ε (A.erase i) γ i u)).symm)

/-- The internal part of the balance, summed over the labels, is the pair form of the internal work. -/
lemma mkl_int_pairs {ζ : ℝ → ℝ} {ε : ℝ} (A : Finset (Fin N)) (γ : ℝ → Config N) (u : ℝ) (g : Fin N → Pos) :
    ∑ i ∈ A, inner ℝ (mkl_int ζ ε (A.erase i) γ i u) (g i) =
      ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
        inner ℝ (charge N • coreForce ζ ε ((γ u i).1 - (γ u j).1)) (g i - g j) := by
  have hF : ∀ i j : Fin N, charge N • coreForce ζ ε ((γ u j).1 - (γ u i).1) =
      -(charge N • coreForce ζ ε ((γ u i).1 - (γ u j).1)) := by
    intro i j
    rw [← neg_sub ((γ u i).1) ((γ u j).1), vlc_coreForce_neg, smul_neg]
  have hF0 : ∀ i : Fin N, charge N • coreForce ζ ε ((γ u i).1 - (γ u i).1) = 0 := by
    intro i; simp [vlc_coreForce_zero]
  rw [← mkl_zb_pairs A g (fun i j => charge N • coreForce ζ ε ((γ u i).1 - (γ u j).1)) hF hF0]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  unfold mkl_int
  rw [Finset.smul_sum, sum_inner]
  rw [Finset.sum_erase A (f := fun j => inner ℝ (charge N • coreForce ζ ε ((γ u i).1 - (γ u j).1)) (g i))
    (by simp only [sub_self, vlc_coreForce_zero, smul_zero, inner_zero_left])]


/-- A finite sum of interval integrable functions is interval integrable (pointwise sum). -/
lemma mkl_ii_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
  have h := IntervalIntegrable.sum s hf
  convert h using 1
  funext u
  simp [Finset.sum_apply]

/-- The integral of a finite sum of interval integrable functions is the sum of the integrals. -/
lemma mkl_int_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, ∑ i ∈ s, f i u = ∑ i ∈ s, ∫ u in a..b, f i u := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_finsetSum s (fun i hi =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hf i hi))

/-- The integrand of the balance of the centre `α` and the label `i` for the acceleration `a`. -/
noncomputable def mklG {n : ℕ} (Λ U : ℝ) (c : Fin n → Phase) (γ : ℝ → Config N) (i : Fin N) (a : ℝ → Pos)
    (α : Fin n) (u : ℝ) : ℝ :=
  mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s i).1) (fun s => (γ s i).2) a u

/-- **The balance of a family of spatial-velocity bumps for a fixed set `A` (`mkl_family`).**
The number of centres times the crowd `cr` is at most `k`, plus the internal work `ZB`, plus `2 L / U` times the
exterior acceleration. -/
theorem mkl_family {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) (P : Work.Pars) {Λ U L t k cr : ℝ} {n : ℕ}
    {γ : ℝ → Config N} (A : Finset (Fin N)) (c : Fin n → Phase) (τ : Fin n → ℝ)
    (hε : 0 < P.ε) (hΛ : 0 < Λ) (hU : 0 < U) (hL : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L)
    (ht : 0 ≤ t) (htΛ : t ≤ Λ / U) (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0))
    (hA : (A.card : ℝ) ≤ k) (hτ : ∀ α, τ α ∈ Icc 0 t)
    (hsep : ∀ α β, α ≠ β → 100 ≤ max (‖(c α).1 - (c β).1‖ / Λ) (‖(c α).2 - (c β).2‖ / U))
    (hcr : ∀ α, cr ≤ ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) i)) :
    (n : ℝ) * cr ≤ k + |Work.ZB ζ P A (fun _ => 0) γ t
        (fun u z => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u (z.1, v)) z.2)| +
      2 * L / U * ∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ := by
  have hint := mkl_hint hζ hε ht hsys A
  have hxc : ∀ i : Fin N, ContinuousOn (fun s => (γ s i).1) (Icc 0 t) :=
    fun i u hu => (hsys.position i (Finset.mem_univ _) u hu).continuousWithinAt
  have hvc : ∀ i : Fin N, ContinuousOn (fun s => (γ s i).2) (Icc 0 t) :=
    fun i u hu => (hsys.velocity i (Finset.mem_univ _) u hu).continuousWithinAt
  -- the balance of one bump along one label
  have hbal : ∀ α, ∀ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) i) - mkl_b Λ U (c α).1 (c α).2 0 (γ 0 i)
      = ∫ u in (0 : ℝ)..(τ α), mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u := by
    intro α i _
    have hx : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => (γ s i).1) ((fun s => (γ s i).2) u) (Icc 0 t) u :=
      fun u hu => hsys.position i (Finset.mem_univ _) u hu
    have hv : ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => (γ s i).2)
        ((fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) u) (Icc 0 t) u := by
      intro u hu
      simpa [mkl_int] using hsys.velocity i (Finset.mem_univ _) u hu
    have hac : ContinuousOn (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) (Icc 0 t) :=
      mkl_force_cont hζ hε hsys _ i (fun j hj => Finset.ne_of_mem_erase hj)
    exact mkl_ftc Λ U (c α).1 (c α).2 (fun s => (γ s i).1) (fun s => (γ s i).2)
      (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) t 0 (τ α) le_rfl (hτ α).1 (hτ α).2 hx hv hac
  -- continuity of the integrand, for the full acceleration
  have hGc : ∀ α, ∀ i ∈ A, ContinuousOn (mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α)
      (Icc 0 t) := fun α i _ => by
    have hac : ContinuousOn (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) (Icc 0 t) :=
      mkl_force_cont hζ hε hsys _ i (fun j hj => Finset.ne_of_mem_erase hj)
    exact mkl_G_cont Λ U (c α).1 (c α).2 (hxc i) (hvc i) hac
  -- the acceleration splits into the internal and the exterior parts
  have hsplit : ∀ i ∈ A, ∀ s, mkl_int ζ P.ε (Finset.univ.erase i) γ i s =
      mkl_int ζ P.ε (A.erase i) γ i s + Work.acc ζ P.ε A (γ s) i := by
    intro i _ s
    unfold mkl_int Work.acc
    rw [← smul_add, vlc_split_sum A i (fun j => coreForce ζ P.ε ((γ s i).1 - (γ s j).1))]
  have hGsplit : ∀ α, ∀ i ∈ A, ∀ u, mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u =
      mklG Λ U c γ i (fun s => mkl_int ζ P.ε (A.erase i) γ i s) α u +
        mklG Λ U c γ i (fun s => Work.acc ζ P.ε A (γ s) i) α u := by
    intro α i hi u
    have e : (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) =
        fun s => (fun s => mkl_int ζ P.ε (A.erase i) γ i s) s + (fun s => Work.acc ζ P.ε A (γ s) i) s :=
      funext (fun s => hsplit i hi s)
    unfold mklG
    rw [e]
    exact mkl_G_add _ _ _ _ _ _ _ _ _
  -- the balance summed over the centres and the labels
  have hsum1 : (n : ℝ) * cr ≤ ∑ α, ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) i) := by
    have e : (n : ℝ) * cr = ∑ _α : Fin n, cr := by simp
    rw [e]
    exact Finset.sum_le_sum (fun α _ => hcr α)
  have hsum2 : ∑ α, ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) i) =
      ∑ α, ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 0 (γ 0 i) +
        ∑ α, ∑ i ∈ A, ∫ u in (0 : ℝ)..(τ α), mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    linarith [hbal α i hi]
  -- the initial term: each label is in at most one active bump
  have hinit : ∑ α, ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 0 (γ 0 i) ≤ k := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ i ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun i _ =>
          mkl_b_sum_le hΛ hU (fun α => (c α).1) (fun α => (c α).2) hsep Finset.univ 0 (γ 0 i))
      _ = A.card := by simp
      _ ≤ k := hA
  -- integrability and the splitting of the integrand
  have hIte : ∀ α, ∀ i ∈ A, IntervalIntegrable (fun u => if u ∈ Iio (τ α) then
      mklG Λ U c γ i (fun s => mkl_int ζ P.ε (A.erase i) γ i s) α u else 0) volume 0 t := fun α i hi =>
    vlc_ite_int (P := Iio (τ α)) ht measurableSet_Iio (mkl_G_cont Λ U (c α).1 (c α).2 (hxc i) (hvc i)
      (mkl_force_cont hζ hε hsys (A.erase i) i (fun j hj => Finset.ne_of_mem_erase hj)))
  have hIteE : ∀ α, ∀ i ∈ A, IntervalIntegrable (fun u => if u ∈ Iio (τ α) then
      mklG Λ U c γ i (fun s => Work.acc ζ P.ε A (γ s) i) α u else 0) volume 0 t := fun α i hi =>
    vlc_ite_int (P := Iio (τ α)) ht measurableSet_Iio (mkl_G_cont Λ U (c α).1 (c α).2 (hxc i) (hvc i)
      (mkl_acc_cont hζ hε hsys A i))
  have hIteF : ∀ α, ∀ i ∈ A, IntervalIntegrable (fun u => if u ∈ Iio (τ α) then
      mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u else 0) volume 0 t := fun α i hi =>
    vlc_ite_int (P := Iio (τ α)) ht measurableSet_Iio (hGc α i hi)
  have hPhi : ∀ u, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
      mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u else 0) =
      ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then mklG Λ U c γ i (fun s => mkl_int ζ P.ε (A.erase i) γ i s) α u else 0) +
      ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then mklG Λ U c γ i (fun s => Work.acc ζ P.ε A (γ s) i) α u else 0) := by
    intro u
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    split_ifs
    · rw [hGsplit α i hi u]
    · simp
  have hwin : ∀ α, ∑ i ∈ A, ∫ u in (0 : ℝ)..(τ α), mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u =
      ∫ u in (0 : ℝ)..t, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u else 0) := by
    intro α
    rw [mkl_int_sum A _ ht (fun i hi => hIteF α i hi)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    exact mkl_int_ite (hτ α) (hGc α i hi)
  have hsumint : ∑ α, ∑ i ∈ A, ∫ u in (0 : ℝ)..(τ α), mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u =
      ∫ u in (0 : ℝ)..t, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u else 0) := by
    rw [Finset.sum_congr rfl (fun α _ => hwin α)]
    exact (mkl_int_sum Finset.univ (fun α u => ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u else 0)) ht
      (fun α _ => mkl_ii_sum A _ (fun i hi => hIteF α i hi))).symm
  -- the splitting of the integral into the internal and the exterior parts
  have hIntInt : IntervalIntegrable (fun u => ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
      mklG Λ U c γ i (fun s => mkl_int ζ P.ε (A.erase i) γ i s) α u else 0)) volume 0 t :=
    mkl_ii_sum Finset.univ _ (fun α _ => mkl_ii_sum A _ (fun i hi => hIte α i hi))
  have hIntExt : IntervalIntegrable (fun u => ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
      mklG Λ U c γ i (fun s => Work.acc ζ P.ε A (γ s) i) α u else 0)) volume 0 t :=
    mkl_ii_sum Finset.univ _ (fun α _ => mkl_ii_sum A _ (fun i hi => hIteE α i hi))
  have hsplitInt : ∫ u in (0 : ℝ)..t, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => mkl_int ζ P.ε (Finset.univ.erase i) γ i s) α u else 0) =
      (∫ u in (0 : ℝ)..t, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => mkl_int ζ P.ε (A.erase i) γ i s) α u else 0)) +
      ∫ u in (0 : ℝ)..t, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => Work.acc ζ P.ε A (γ s) i) α u else 0) := by
    rw [← intervalIntegral.integral_add hIntInt hIntExt]
    exact intervalIntegral.integral_congr (fun u _ => hPhi u)
  -- the internal part is the internal work
  have hZ : ∫ u in (0 : ℝ)..t, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => mkl_int ζ P.ε (A.erase i) γ i s) α u else 0) =
      Work.ZB ζ P A (fun _ => 0) γ t (fun u z => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u (z.1, v)) z.2) := by
    unfold Work.ZB Work.pairs
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu' : u ∈ Icc 0 t := by rwa [uIcc_of_le ht] at hu
    have hmem : Sparse.members A (fun _ => 0) u = A := Finset.filter_true_of_mem (fun i _ => hu'.1)
    simp only [hmem]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => mkl_int_pointwise A γ c τ u i)) ?_
    exact mkl_int_pairs A γ u (fun i => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u ((γ u i).1, v)) (γ u i).2)
  -- the exterior part is bounded by the exterior acceleration
  have hExt : ∫ u in (0 : ℝ)..t, ∑ α, ∑ i ∈ A, (if u ∈ Iio (τ α) then
        mklG Λ U c γ i (fun s => Work.acc ζ P.ε A (γ s) i) α u else 0) ≤
      ∫ u in (0 : ℝ)..t, 2 * L / U * ∑ i ∈ A, ‖Work.acc ζ P.ε A (γ u) i‖ := by
    refine intervalIntegral.integral_mono_on ht hIntExt (hint.const_mul _) (fun u hu => ?_)
    have h := mkl_ext_bound (ζ := ζ) (ε := P.ε) hL hΛ hU c τ hsep A γ hu.1 (hu.2.trans htΛ)
    rw [Finset.sum_comm]
    exact (le_abs_self _).trans h
  rw [intervalIntegral.integral_const_mul] at hExt
  have key := hsumint
  linarith [hsum1, hsum2, hinit, hsplitInt, hZ, hExt, le_abs_self (Work.ZB ζ P A (fun _ => 0) γ t
    (fun u z => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u (z.1, v)) z.2))]

end ChaosF.Proofs
