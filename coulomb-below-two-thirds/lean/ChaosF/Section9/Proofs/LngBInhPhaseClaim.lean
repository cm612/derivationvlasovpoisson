module

public import ChaosF.Section9.Proofs.LngBInhVelClaim
public import ChaosF.Section3.Proofs.MkLargeD
public import ChaosF.Section3.Proofs.MkLargeH
public import ChaosF.Section9.Proofs.LngBInhEncIntegral

/-! # Part F, Section 9: the long-prefix bound for separated phase centres (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set MeasureTheory Classical

private lemma lngB_phase_acc_linear (Λ U : ℝ) (y w : Pos) (x v : ℝ → Pos) (u : ℝ)
    {ι : Type*} (s : Finset ι) (a : ι → Pos) :
    mkl_G Λ U y w x v (fun _ => ∑ j ∈ s, a j) u =
      ∑ j ∈ s, mkl_G Λ U y w x v (fun _ => a j) u := by
  unfold mkl_G
  simp only [Finset.smul_sum, ← Finset.sum_neg_distrib, map_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]

private lemma lngB_phase_balance {N n : ℕ} (ζ : ℝ → ℝ) (hζ : ContinuousOn ζ (Ici 0))
    (P : Work.Pars) (A : Finset (Fin N)) (e : Fin N → ℝ) (γ : ℝ → Config N)
    (c : Fin n → Phase) (τ : Fin n → ℝ) (i : Fin n → Fin N)
    {t Λ U L : ℝ} (ht : 0 ≤ t) (hε : 0 < P.ε) (hΛ : 0 < Λ) (hU : 0 < U)
    (hL : ∀ x : Pos, ‖fderiv ℝ vlc_psi x‖ ≤ L) (htΛ : t ≤ Λ / U)
    (hsys : Sparse.IsSystem ζ P.ε Finset.univ 0 t γ (fun _ _ => 0))
    (he : ∀ j ∈ A, 0 ≤ e j) (hτ : ∀ α, τ α ∈ Icc 0 t)
    (hi : ∀ α, i α ∈ A ∧ e (i α) ≤ τ α)
    (hsep : ∀ α β, α ≠ β → 100 ≤ max (‖(c α).1 - (c β).1‖ / Λ) (‖(c α).2 - (c β).2‖ / U))
    (hzero : ∀ α j, j ∈ A → e j ≤ τ α → mkl_b Λ U (c α).1 (c α).2 (e j) (γ (e j) j) = 0)
    (hone : ∀ α, mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) (i α)) = 1)
    (hint : IntervalIntegrable (fun u => ∑ j ∈ Sparse.members A e u,
      ‖Work.acc ζ P.ε (Sparse.members A e u) (γ u) j‖) volume 0 t) :
    (n : ℝ) ≤ |Work.ZB ζ P A e γ t
        (fun u z => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u (z.1, v)) z.2)| +
      2 * L / U * ∫ u in (0 : ℝ)..t, ∑ j ∈ Sparse.members A e u,
        ‖Work.acc ζ P.ε (Sparse.members A e u) (γ u) j‖ := by
  let S := Sparse.members A e
  let a := fun j => mkl_int ζ P.ε (Finset.univ.erase j) γ j
  let G := fun α j (v : ℝ → Pos) u => mklG Λ U c γ j v α u
  let J := fun u => ∑ j ∈ S u, ∑ α : Fin n, if u ∈ Iio (τ α) then G α j (a j) u else 0
  let B := fun u => ∑ j ∈ S u, ∑ α : Fin n, if u ∈ Iio (τ α) then
    G α j (mkl_int ζ P.ε ((S u).erase j) γ j) u else 0
  let Y := fun u => ∑ j ∈ S u, ∑ α : Fin n, if u ∈ Iio (τ α) then
    G α j (fun v => Work.acc ζ P.ε (S u) (γ v) j) u else 0
  have hx (j : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) := hsys.position j (Finset.mem_univ _) u hu
  have hv (j : Fin N) (u : ℝ) (hu : u ∈ Icc 0 t) :
      HasDerivWithinAt (fun v => (γ v j).2) (a j u) (Icc 0 t) u := by
    simpa only [a, mkl_int, add_zero] using hsys.velocity j (Finset.mem_univ _) u hu
  have ha (j : Fin N) : ContinuousOn (a j) (Icc 0 t) :=
    mkl_force_cont hζ hε hsys _ j (fun _ hj => Finset.ne_of_mem_erase hj)
  have hGc (α : Fin n) (j : Fin N) (F : ℝ → Pos) (hF : ContinuousOn F (Icc 0 t)) :
      ContinuousOn (G α j F) (Icc 0 t) :=
    mkl_G_cont Λ U (c α).1 (c α).2 (fun u hu => (hx j u hu).continuousWithinAt)
      (fun u hu => (hv j u hu).continuousWithinAt) hF
  let Fj := fun α j u => if e j ≤ u ∧ u < τ α then G α j (a j) u else 0
  have hFj (α : Fin n) (j : Fin N) : IntervalIntegrable (Fj α j) volume 0 t :=
    ec_ite_Ico ht (hGc α j (a j) (ha j))
  have hJ : J = fun u => ∑ α : Fin n, ∑ j ∈ A, Fj α j u := by
    funext u
    unfold J
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [S, Sparse.members, Finset.sum_filter, Fj, mem_Iio]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : e j ≤ u <;> simp [h]
  have hJint : IntervalIntegrable J volume 0 t := by
    rw [hJ]
    exact mkl_ii_sum _ _ fun α _ => mkl_ii_sum _ _ fun j _ => hFj α j
  have hlower : (n : ℝ) ≤ ∫ u in (0 : ℝ)..t, J u := by
    rw [hJ, intervalIntegral.integral_finsetSum (f := fun α u => ∑ j ∈ A, Fj α j u)
      (fun α _ => mkl_ii_sum A _ (fun j _ => hFj α j))]
    calc
      (n : ℝ) = ∑ _α : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum fun α _ => ?_
        rw [intervalIntegral.integral_finsetSum (f := Fj α) (fun j _ => hFj α j)]
        have hpiece (j : Fin N) (hj : j ∈ A) :
            (∫ u in (0 : ℝ)..t, Fj α j u) =
              if e j ≤ τ α then mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) j) else 0 := by
          by_cases h : e j ≤ τ α
          · rw [ite_eq_left h]
            change (∫ u in (0 : ℝ)..t, if e j ≤ u ∧ u < τ α then G α j (a j) u else 0) = _
            -- The indicator restricts the integral to the interval between entry and observation.
            have heq : (fun u => if e j ≤ u ∧ u < τ α then G α j (a j) u else 0) =
                (Ico (e j) (τ α)).indicator (G α j (a j)) := by
              funext u
              by_cases h' : e j ≤ u ∧ u < τ α <;> simp [Set.indicator, h']
            have hsub : Ico (e j) (τ α) ⊆ Icc 0 t := fun _ hu =>
              ⟨(he j hj).trans hu.1, hu.2.le.trans (hτ α).2⟩
            rw [heq, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
              setIntegral_indicator measurableSet_Ico, inter_eq_right.mpr hsub, integral_Ico_eq_integral_Ioo,
              ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h]
            have hbal := mkl_ftc Λ U (c α).1 (c α).2 (fun q => (γ q j).1) (fun q => (γ q j).2)
              (a j) t (e j) (τ α) (he j hj) h (hτ α).2 (hx j) (hv j) (ha j)
            change _ - _ = (∫ u in e j..τ α, G α j (a j) u) at hbal
            rw [hzero α j hj h, sub_zero] at hbal
            exact hbal.symm
          · rw [ite_eq_right h]
            have hz : Fj α j = fun _ => 0 := by
              funext u
              exact ite_eq_right (fun hu => h (hu.1.trans hu.2.le))
            rw [hz, intervalIntegral.integral_zero]
        rw [Finset.sum_congr rfl hpiece]
        have hval : (if e (i α) ≤ τ α then
            mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) (i α)) else 0) = 1 := by
          rw [ite_eq_left (hi α).2, hone α]
        rw [← hval]
        exact Finset.single_le_sum (f := fun j => if e j ≤ τ α then
          mkl_b Λ U (c α).1 (c α).2 (τ α) (γ (τ α) j) else 0)
          (fun j _ => by split_ifs; exacts [(mkl_b_range _ _ _ _ _ _).1, le_rfl]) (hi α).1
  have hsplit (u : ℝ) : J u = B u + Y u := by
    unfold J B Y
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with ha'
    · have h :
          a j u = mkl_int ζ P.ε ((S u).erase j) γ j u + Work.acc ζ P.ε (S u) (γ u) j := by
        unfold a mkl_int Work.acc
        rw [← smul_add, vlc_split_sum (S u) j _]
      unfold G mklG
      exact (congrArg (fun v => mkl_G Λ U (c α).1 (c α).2 (fun s => (γ s j).1)
        (fun s => (γ s j).2) (fun _ => v) u) h).trans (mkl_G_add _ _ _ _ _ _ _ _ _)
    · simp
  have hYint : IntervalIntegrable Y volume 0 t := by
    let F := fun α j l u => G α j
      (fun v => charge N • coreForce ζ P.ε ((γ v j).1 - (γ v l).1)) u
    have hy : Y = fun u => ∑ j ∈ A, ∑ α : Fin n, ∑ l : Fin N,
        if u ∈ {u | e j ≤ u ∧ u < τ α} ∩ {u | ¬ (l ∈ A ∧ e l ≤ u) ∧ l ≠ j}
        then F α j l u else 0 := by
      funext u
      simp only [Y, S, Sparse.members, Finset.sum_filter, mem_Iio]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : e j ≤ u
      · rw [ite_eq_left hj]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases htα : u < τ α
        · rw [ite_eq_left htα]
          simp only [mem_inter_iff, mem_ofPred_eq, hj, htα, and_self, true_and]
          rw [← Finset.sum_filter]
          let A' := Finset.univ.filter (fun l => ¬ (l ∈ A ∧ e l ≤ u) ∧ l ≠ j)
          let force := fun l : Fin N => charge N • coreForce ζ P.ε ((γ u j).1 - (γ u l).1)
          have he : Work.acc ζ P.ε (S u) (γ u) j = ∑ l ∈ A', force l := by
            unfold Work.acc
            rw [Finset.smul_sum]
            refine Finset.sum_congr ?_ fun l _ => rfl
            ext l
            simp only [S, A', Sparse.members, Finset.mem_filter, Finset.mem_univ, true_and]
          calc
            _ = mkl_G Λ U (c α).1 (c α).2 (fun v => (γ v j).1) (fun v => (γ v j).2)
                (fun _ => ∑ l ∈ A', force l) u := by
              exact congrArg (fun z : Pos => mkl_G Λ U (c α).1 (c α).2
                (fun v => (γ v j).1) (fun v => (γ v j).2) (fun _ => z) u) he
            _ = _ := lngB_phase_acc_linear Λ U (c α).1 (c α).2 _ _ u A' force
        · simp [htα]
      · simp [hj]
    rw [hy]
    refine mkl_ii_sum A _ fun j _ => mkl_ii_sum _ _ fun α _ => mkl_ii_sum _ _ fun l _ => ?_
    have hFc : ContinuousOn (F α j l) (Icc 0 t) := by
      refine hGc α j _ ?_
      by_cases h : l = j
      · subst l
        simpa only [sub_self, vlc_coreForce_zero, smul_zero] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : Pos)) (Icc 0 t))
      · have ha' := mkl_force_cont hζ hε hsys ({l} : Finset (Fin N)) j
          (fun k hk => by simpa only [Finset.mem_singleton.mp hk] using h)
        simpa only [mkl_int, Finset.sum_singleton] using ha'
    have hp := (vlc_set_meas2 (e j) (τ α)).inter (vlc_meas_S A e l j)
    have hi' := vlc_ite_int ht hp hFc
    convert hi' using 1
    funext u
    by_cases h : u ∈ {u | e j ≤ u ∧ u < τ α} ∩ {u | ¬ (l ∈ A ∧ e l ≤ u) ∧ l ≠ j} <;>
      simp only [h, ite_true, ite_false]
  have hBint : IntervalIntegrable B volume 0 t := by
    have heq : B = fun u => J u - Y u := funext fun u => by rw [hsplit]; ring
    rw [heq]
    exact hJint.sub hYint
  have hZ : (∫ u in (0 : ℝ)..t, B u) = Work.ZB ζ P A e γ t
      (fun u z => gradient (fun v => Work.bumps vlc_psi (Λ / 2) U c τ True u (z.1, v)) z.2) := by
    unfold Work.ZB Work.pairs
    apply intervalIntegral.integral_congr
    intro u _
    exact (Finset.sum_congr rfl (fun j _ => mkl_int_pointwise (S u) γ c τ u j)).trans
      (mkl_int_pairs (S u) γ u _)
  have hY : (∫ u in (0 : ℝ)..t, Y u) ≤
      2 * L / U * ∫ u in (0 : ℝ)..t, ∑ j ∈ S u, ‖Work.acc ζ P.ε (S u) (γ u) j‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht hYint (hint.const_mul _) fun u hu => ?_
    exact (le_abs_self _).trans (mkl_ext_bound hL hΛ hU c τ hsep (S u) γ hu.1 (hu.2.trans htΛ))
  have hJsplit : (∫ u in (0 : ℝ)..t, J u) = (∫ u in (0 : ℝ)..t, B u) + ∫ u in (0 : ℝ)..t, Y u := by
    rw [← intervalIntegral.integral_add hBint hYint]
    exact intervalIntegral.integral_congr fun u _ => hsplit u
  exact hlower.trans (hJsplit.le.trans (add_le_add (hZ.le.trans (le_abs_self _)) hY))

private lemma lngB_phase_norm_int {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N))
    (e : Fin N → ℝ) (γ : ℝ → Config N) {t : ℝ} (ht : 0 ≤ t)
    (hcont : ∀ i j, ContinuousOn (fun u => coreForce ζ ε ((γ u i).1 - (γ u j).1)) (Icc 0 t)) :
    IntervalIntegrable (fun u => ∑ j ∈ Sparse.members A e u,
      ‖Work.acc ζ ε (Sparse.members A e u) (γ u) j‖) volume 0 t := by
  have h (j : Fin N) : IntervalIntegrable
      (fun u => ‖Work.acc ζ ε (Sparse.members A e u) (γ u) j‖) volume 0 t := by
    simp_rw [vlc_acc_pieces]
    exact vlc_norm_sum_int _ ht (fun l => {v : ℝ | ¬ (l ∈ A ∧ e l ≤ v) ∧ l ≠ j})
      (fun l v => charge N • coreForce ζ ε ((γ v j).1 - (γ v l).1))
      (fun l => vlc_meas_S A e l j) (fun l _ =>
        (continuousOn_const : ContinuousOn (fun _ : ℝ => charge N) (Icc 0 t)).smul (hcont j l))
  simp only [Sparse.members, Finset.sum_filter]
  exact mkl_ii_sum _ _ fun j _ => vlc_ite_of_int ht (h j) (P := {u : ℝ | e j ≤ u}) measurableSet_Ici

private lemma lngB_phase_horizon (CR : ℝ) (_hCR : 1 ≤ CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β →
      D.k ≤ CR * likelihoodScale N →
      D.k ≤ 2 * sc xT N * sc eW N / D.ε ∧
      2 * sc xT N * sc eW N / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧ 2 * sc xT N ≤ 1 := by
  obtain ⟨N₁, h₁⟩ := lp_absorb CR (100 * eta) (by norm_num [eta])
  obtain ⟨N₂, h₂⟩ := lp_absorb 2 (1834 * eta) (by norm_num [eta])
  obtain ⟨N₃, h₃⟩ := lp_absorb 2 (-xT) (by norm_num [xT, eta])
  refine ⟨N₁ + N₂ + N₃, ?_⟩
  intro N hN' hN D hβ hk
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hpow : 2 * sc xT N * sc eW N / D.ε = 2 * (N : ℝ) ^ (xT + eW + D.β) := by
    unfold sc Block.ε coreRadius
    rw [mul_assoc, ← Real.rpow_add hn, mul_div_assoc, ← Real.rpow_sub hn]
    congr 2
    ring
  rw [hpow]
  refine ⟨?_, ?_, ?_⟩
  · refine hk.trans ?_
    calc
      _ ≤ (N : ℝ) ^ (100 * eta) * likelihoodScale N :=
        mul_le_mul_of_nonneg_right (h₁ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ ≤ (N : ℝ) ^ (xT + eW + D.β) := by
        unfold likelihoodScale
        rw [← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, eW, eta]; linarith [hβ.1])
      _ ≤ _ := by
        have h := Real.rpow_nonneg hn.le (xT + eW + D.β)
        linarith
  · calc
      _ ≤ (N : ℝ) ^ (1834 * eta) * (N : ℝ) ^ (xT + eW + D.β) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ ≤ _ := by
        rw [← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, eW, eta]; linarith [hβ.2])
  · calc
      _ ≤ (N : ℝ) ^ (-xT) * sc xT N :=
        mul_le_mul_of_nonneg_right (h₃ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = _ := by unfold sc; rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]

theorem lngB_inh_phase_claim (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (R' : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R' Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ (n' : ℕ) (c : Fin n' → Phase) (τ : Fin n' → ℝ) (i : Fin n' → Fin N), (n' : ℝ) ≤ D.k →
          (∀ α, τ α ∈ Icc 0 t) → (∀ α, i α ∈ before D H n ∧ entry D H (i α) ≤ τ α) →
          (∀ α, c α = Sparse.mark (sc xT N) 0 (τ α) (D.γ (τ α) (i α))) →
          (∀ α, ∀ l ∈ before D H n, entry D H l ≤ τ α →
            300 * sc eW N < ‖c α - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖) →
          (∀ α β, α ≠ β → 300 * sc eW N ≤ ‖c α - c β‖) → (n' : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k := by
  obtain ⟨md, κd, hκd, hdata⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  obtain ⟨mf, κf, hκf, hfree⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨max md mf, min κd κf, lt_min hκd hκf, ?_⟩
  intro P hP Cs hCs
  obtain ⟨C₀, hC₀, Nd, hNd⟩ := hdata P (lngB_inh_big hP (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨Nf, hNf⟩ := hfree P (lngB_inh_big hP (le_max_right _ _) (min_le_right _ _))
  obtain ⟨Nh, hNh⟩ := lngB_phase_horizon P.CR hP.pos.2.1
  obtain ⟨C, hC, Nb, hNb⟩ := hB Cf T pad Cf cf (1 / 10000) C₀ (1 / 40000)
    (by norm_num [sigmaStar, eta]) hC₀ (by norm_num [sigmaStar, eta]) 3 vlc_psi vlc_psi_contDiff
    (fun _ hx => vlc_psi_one hx) (fun _ hx => vlc_psi_zero hx) vlc_psi_range
  obtain ⟨L, hL₀, hL⟩ := vlc_grad_bound
  obtain ⟨Na, hNa⟩ := lp_absorb (2 * C + 2 * L * Cs) (1 / 80000) (by norm_num)
  refine ⟨1 / 80000, by norm_num, Nd + Nf + Nh + Nb + Na, ?_⟩
  intro E hζE hTE N hn' hN R' Z te g D hov hD H hh n t hp n' c τ i hk hτ hi hc hfar hsep
  let A := before D H n
  let X := sc xT N
  let U := sc eW N
  let Λ := 2 * X * U
  let y := fun α : Fin n' => (X • (c α).1, (c α).2)
  let Q : Work.Pars := ⟨U, D.ε, D.k, Λ / D.ε, (lngB_inh_par D).κ⟩
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hx : 0 < X := Real.rpow_pos_of_pos hn _
  have hu : 0 < U := Real.rpow_pos_of_pos hn _
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hn _
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hcb : CutoffBound Cf D.ζ := by rw [hζD, ← hζE]; exact hov.good.core
  have hcut : Cutoff D.ζ := hζD.symm ▸ hζ
  have ht : t ∈ Icc 0 D.tf := ⟨hp.1.2.1, hp.1.2.2.1⟩
  have htΛ : t ≤ Λ / U := by
    have he : Λ / U = 2 * X := by dsimp only [Λ]; exact mul_div_cancel_right₀ _ hu.ne'
    rw [he]
    exact ht.2.trans hD.physical.range.2
  have hΛeq : Q.Th * Q.ε = Λ := by
    change Λ / D.ε * D.ε = Λ
    exact div_mul_cancel₀ _ hε.ne'
  have hhor : Q.Th * (Q.ε / Q.U) = Λ / U := by rw [← mul_div_assoc, hΛeq]
  obtain ⟨hd, _⟩ := hNd E hζE hTE N (by omega) hN R' Z te g D hov hD H hh n t hp
  obtain ⟨hkh, hhalf, hX⟩ := hNh N (by omega) hN D hD.physical.beta hD.k_up
  have hQ : Work.Data D.ζ Q (1 / 10000) C₀ 3 A (entry D H) D.γ t :=
    mkl_rehorizon hd (Λ / D.ε) hkh hhalf (by change t ≤ Q.Th * (Q.ε / Q.U); rwa [hhor])
  have hU1 : Q.U ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eW, eta])
  have hTh1 : Q.Th * (Q.ε / Q.U) ≤ 1 := by
    rw [hhor]
    exact (mul_div_cancel_right₀ (2 * X) hu.ne').le.trans hX
  have hsep' (α β : Fin n') (hne : α ≠ β) :
      100 ≤ max (‖(y α).1 - (y β).1‖ / Λ) (‖(y α).2 - (y β).2‖ / U) := by
    have h := hsep α β hne
    rw [Prod.norm_def, le_max_iff] at h
    change 300 * U ≤ ‖(c α).1 - (c β).1‖ ∨ 300 * U ≤ ‖(c α).2 - (c β).2‖ at h
    rcases h with h | h
    · apply le_max_of_le_left
      rw [le_div_iff₀ hΛ]
      change 100 * Λ ≤ ‖X • (c α).1 - X • (c β).1‖
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hx.le]
      dsimp only [Λ]
      nlinarith [mul_le_mul_of_nonneg_left h hx.le]
    · apply le_max_of_le_right
      rw [le_div_iff₀ hu]
      change 100 * U ≤ ‖(c α).2 - (c β).2‖
      linarith
  have hmark (a : ℝ) (z : Phase) (α : Fin n') :
      z.1 - a • z.2 - (y α).1 = X • ((Sparse.mark X 0 a z).1 - (c α).1) := by
    simp only [Sparse.mark, sub_zero, y, smul_sub, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
    rw [← mul_assoc X X⁻¹ a, mul_inv_cancel₀ hx.ne', one_mul]
  have hone (α : Fin n') : mkl_b Λ U (y α).1 (y α).2 (τ α) (D.γ (τ α) (i α)) = 1 := by
    apply mkl_b_one hΛ hu
    · rw [hmark, ← hc α, sub_self, smul_zero, norm_zero]
      positivity
    · change ‖(D.γ (τ α) (i α)).2 - (c α).2‖ ≤ _
      simp only [hc α, Sparse.mark, sub_self, norm_zero]
      positivity
  have hzero (α : Fin n') (j : Fin N) (hj : j ∈ A) (hej : entry D H j ≤ τ α) :
      mkl_b Λ U (y α).1 (y α).2 (entry D H j) (D.γ (entry D H j) j) = 0 := by
    let e := entry D H j
    let z := D.γ e j
    have he : e ∈ Icc 0 D.tf :=
      ⟨lngA_entry_nonneg D hD.physical.range.1 H hh.range j, hej.trans ((hτ α).2.trans ht.2)⟩
    have hf := hNf E.f N (by omega) hN D hζD hD H hh e he j le_rfl
    have hs : sc xr N / 100 ≤ U := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1 (show xr ≤ eW by norm_num [xr, eW, eta])
      have h₀ : 0 ≤ sc xr N := Real.rpow_nonneg hn.le _
      change sc xr N ≤ U at h
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (c α) (Sparse.mark X 0 e z)
      (Sparse.mark X 0 0 (D.γ 0 j))
    have hfar' : 299 * U ≤ ‖Sparse.mark X 0 e z - c α‖ := by
      rw [norm_sub_rev (Sparse.mark X 0 e z) (c α)]
      linarith [hfar α j hj hej, hf.trans hs]
    rw [Prod.norm_def, le_max_iff] at hfar'
    change 299 * U ≤ ‖(Sparse.mark X 0 e z).1 - (c α).1‖ ∨ 299 * U ≤ ‖z.2 - (c α).2‖ at hfar'
    rcases hfar' with h | h
    · apply mkl_b_zero_spatial hΛ
      rw [hmark, norm_smul, Real.norm_of_nonneg hx.le]
      dsimp only [Λ]
      nlinarith [mul_le_mul_of_nonneg_left h hx.le]
    · unfold mkl_b
      have hz : vlc_psi (U⁻¹ • (z.2 - (y α).2)) = 0 := by
        apply vlc_psi_zero
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le), le_inv_mul_iff₀ hu]
        change U * 10 ≤ ‖z.2 - (c α).2‖
        linarith
      change _ * vlc_psi (U⁻¹ • (z.2 - (y α).2)) = 0
      rw [hz, mul_zero]
  have hcont (i j : Fin N) : ContinuousOn
      (fun u => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)) (Icc 0 t) := by
    by_cases h : i = j
    · subst j
      simp only [sub_self]
      exact continuousOn_const
    · exact (lngB_force_cont D hD.physical hN i j h).mono (Icc_subset_Icc_right ht.2)
  have hbal := lngB_phase_balance D.ζ hcut.smooth.continuousOn Q A (entry D H) D.γ y τ i
    ht.1 hε hΛ hu hL htΛ hQ.system (fun j _ => lngA_entry_nonneg D hD.physical.range.1 H hh.range j)
    hτ hi hsep' hzero hone (lngB_phase_norm_int D.ζ D.ε A (entry D H) D.γ ht.1 hcont)
  obtain ⟨_, hb⟩ := hNb D.ζ hcut hcb N (by omega) hN Q A (entry D H) D.γ t hQ hU1 hTh1
  have hb' := (hb n' y τ hk hτ).1 (by rw [hΛeq]; exact hsep')
  rw [hΛeq] at hb'
  have hk₀ : 0 ≤ D.k := zero_le_one.trans hQ.pos.2.2.1
  have hs₂ : Real.sqrt (charge N / D.ε) ^ 2 = charge N / D.ε :=
    Real.sq_sqrt (div_nonneg (by unfold charge; positivity) hε.le)
  have hy₂ : ((N : ℝ) ^ (-(1 / 20000 : ℝ))) ^ 2 = (N : ℝ) ^ (-(1 / 10000 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num
  have hsmall : D.k * (Real.sqrt (charge N / D.ε) ^ 2 / U ^ 2) ≤
      ((N : ℝ) ^ (-(1 / 20000 : ℝ))) ^ 2 := by rw [hs₂, hy₂]; exact hQ.small
  have hg : Work.gain Q N / U ^ 2 ≤ 2 * D.k * (N : ℝ) ^ (-(1 / 20000 : ℝ)) :=
    vc5_gain hQ.pos.2.2.1 hu le_rfl (Real.sqrt_nonneg _) (Real.rpow_nonneg hn.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)) hsmall
  have hgi : C * (N : ℝ) ^ (1 / 40000 : ℝ) * Work.gain Q N / U ^ 2 ≤
      2 * C * ((N : ℝ) ^ (-(1 / 40000 : ℝ)) * D.k) := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_
    have h : (N : ℝ) ^ (1 / 40000 : ℝ) * (N : ℝ) ^ (-(1 / 20000 : ℝ)) =
        (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by rw [← Real.rpow_add hn]; norm_num
    calc
      _ = 2 * C * (((N : ℝ) ^ (1 / 40000 : ℝ) * (N : ℝ) ^ (-(1 / 20000 : ℝ))) * D.k) := by ring
      _ = _ := by rw [h]
  have hext := (lngB_inh_acc hN D hD.physical H hh hp.1).2.trans hp.2.2
  have hratio : X / U ≤ (N : ℝ) ^ (-(1 / 40000 : ℝ)) := by
    change (N : ℝ) ^ xT / (N : ℝ) ^ eW ≤ _
    rw [← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, eW, eta])
  have hext' : (2 * L / U) * (Cs * (D.k * X)) ≤
      (2 * L * Cs) * ((N : ℝ) ^ (-(1 / 40000 : ℝ)) * D.k) := by
    calc
      _ = (2 * L * Cs) * ((X / U) * D.k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hk₀) (by positivity)
  have htot := hbal.trans (add_le_add (hb'.trans hgi)
    ((mul_le_mul_of_nonneg_left hext (by positivity : 0 ≤ 2 * L / U)).trans hext'))
  have hpow : (N : ℝ) ^ (1 / 80000 : ℝ) * (N : ℝ) ^ (-(1 / 40000 : ℝ)) =
      (N : ℝ) ^ (-(1 / 80000 : ℝ)) := by rw [← Real.rpow_add hn]; norm_num
  calc
    _ ≤ (2 * C + 2 * L * Cs) * ((N : ℝ) ^ (-(1 / 40000 : ℝ)) * D.k) := htot.trans_eq (by ring)
    _ ≤ (N : ℝ) ^ (1 / 80000 : ℝ) * ((N : ℝ) ^ (-(1 / 40000 : ℝ)) * D.k) :=
      mul_le_mul_of_nonneg_right (hNa N (by omega)) (by positivity)
    _ = _ := by rw [← mul_assoc, hpow]

end ChaosF.Proofs
