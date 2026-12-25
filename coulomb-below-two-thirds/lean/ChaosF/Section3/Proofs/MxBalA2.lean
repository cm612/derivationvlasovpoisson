module

public import ChaosF.Section3.Proofs.MxBalA2a

/-! # Part F, Section 3: the balance identity b3 for a family of sources (FILE MxBalA2, prefix `mx_`)

Statement b3: for the family `g = mx_fam S k τ X V` of sources with end times `τ j ∈ [0, T]`, the
balance of the sum of `k` over the pairs (label, source) with `entry i ≤ τ j` equals the time integrals
of the velocity-derivative terms, the velocity part `Work.Zv` of the internal work, and the two
external parts. All five integrands are interval integrable on `[0, T]`.
Proof: telescoping (`mx_b1`), the chain rule, the formula for `Work.Ag` of the family (`mx_fam_Ag`), and
the algebra of the internal forces (`mx_b2`). -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The partial derivatives of `k` at a point split into the position and velocity parts (algebra). -/
lemma mx_term {k : Phase → ℝ} (hd : Differentiable ℝ k) (a b w₁ w₂ c : Pos) :
    fderiv ℝ k (a, b) (w₁, w₂ - c) =
      (fderiv ℝ (fun x => k (x, b)) a w₁ - fderiv ℝ (fun v => k (a, v)) b c) + fderiv ℝ k (a, b) (0, w₂) := by
  rw [mx_fd_fst hd, mx_fd_snd hd]
  have e : ((w₁, w₂ - c) : Phase) = (w₁, 0) + ((0, w₂) - (0, c)) := by
    ext <;> simp
  rw [e, map_add, map_sub]
  abel

theorem mx_b3 {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C₀ : ℝ} {Dd : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {T : ℝ} (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ Dd A entry γ T)
    (hent : ∀ i ∈ A, 0 ≤ entry i) (hT : 0 < T)
    {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos} (hs : mx_Src T S J₀ X V X' V')
    (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ) (hτ : ∀ j ∈ S, τ j ∈ Icc 0 T) :
    ∑ j ∈ S, ∑ i ∈ A.filter (fun i => entry i ≤ τ j),
        (k (γ (τ j) i - (X j (τ j), V j (τ j))) - k (γ (entry i) i - (X j (entry i), V j (entry i)))) =
      (∫ u in (0 : ℝ)..T, ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
          fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
      - (∫ u in (0 : ℝ)..T, ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
          fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u))
      + Work.Zv ζ P A entry γ T (mx_fam S k τ X V)
      + (∫ u in (0 : ℝ)..T, ∑ i ∈ Sparse.members A entry u,
          ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      + (∫ u in (0 : ℝ)..T, ∑ i ∈ Sparse.members A entry u,
          Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i)) := by
  have hsys := hd.system
  have hε : 0 < P.ε := hd.pos.2.1
  have hcore : Continuous (coreForce ζ P.ε) := cp_core_continuous hζ hε
  have hk0 : Differentiable ℝ k := hk.differentiable (by simp)
  have hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 T) := fun i t ht =>
    (hsys.position i (Finset.mem_univ i) t ht).continuousWithinAt
  have hv : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 T) := fun i t ht =>
    (hsys.velocity i (Finset.mem_univ i) t ht).continuousWithinAt
  have hcpX : ∀ i, cp_PC T (fun u => (γ u i).1) := fun i => cp_PC_of_continuousOn (hx i)
  have hcpV : ∀ i, cp_PC T (fun u => (γ u i).2) := fun i => cp_PC_of_continuousOn (hv i)
  have hcpXj : ∀ j ∈ S, cp_PC T (X j) := fun j hj => cp_PC_of_continuousOn (hs.cont j hj).1
  have hcpVj : ∀ j ∈ S, cp_PC T (V j) := fun j hj => cp_PC_of_continuousOn (hs.cont j hj).2
  have hcpXd : ∀ j ∈ S, cp_PC T (X' j) := fun j hj =>
    mx_cp_deriv (fun a b ha hab hb hdj => (hs.piece j hj a b ha hab hb hdj).1)
      (fun u hu huJ => (hs.deriv j hj u hu huJ).1)
  have hcpVd : ∀ j ∈ S, cp_PC T (V' j) := fun j hj =>
    mx_cp_deriv (fun a b ha hab hb hdj => (hs.piece j hj a b ha hab hb hdj).2)
      (fun u hu huJ => (hs.deriv j hj u hu huJ).2)
  have hcpF : ∀ i l, cp_PC T (fun u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) := fun i l =>
    cp_PC_of_continuousOn (hcore.comp_continuousOn ((hx i).sub (hx l)))
  have hcpW0 : ∀ i l, cp_PC T (fun u => charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) := fun i l =>
    cp_PC_smul (cp_PC_const (t := T) (charge N)) (hcpF i l)
  have hcpA : ∀ i, cp_PC T (fun u => charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) :=
    fun i => cp_PC_smul (cp_PC_const (t := T) (charge N))
      (cp_PC_sum (Finset.univ.erase i) (fun l u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
        (fun l _ => hcpF i l))
  have hcpP : ∀ i, ∀ j ∈ S, cp_PC T (fun u => ((γ u i).1 - X j u, (γ u i).2 - V j u)) := fun i j hj =>
    cp_PC_pair (cp_PC_sub (hcpX i) (hcpXj j hj)) (cp_PC_sub (hcpV i) (hcpVj j hj))
  have hcpW : ∀ i, ∀ j ∈ S, cp_PC T (fun u => ((γ u i).2 - X' j u,
      charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u)) := fun i j hj =>
    cp_PC_pair (cp_PC_sub (hcpV i) (hcpXd j hj)) (cp_PC_sub (hcpA i) (hcpVd j hj))
  -- the telescoping identity (`mx_b1`)
  have hd' : ∀ i ∈ A.filter (fun i => entry i ≤ T), ∀ j ∈ S, ∀ u ∈ Ioo 0 T, u ∉ J₀ →
      HasDerivAt (fun u => k ((γ u i).1 - X j u, (γ u i).2 - V j u))
        (fderiv ℝ k ((γ u i).1 - X j u, (γ u i).2 - V j u)
          ((γ u i).2 - X' j u, charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u)) u := by
    intro i _ j hj u hu huJ
    obtain ⟨hXd, hVd⟩ := hs.deriv j hj u hu huJ
    have h1 : HasDerivAt (fun u => (γ u i).1) (γ u i).2 u :=
      (hsys.position i (Finset.mem_univ i) u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    have h2 : HasDerivAt (fun u => (γ u i).2)
        (charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) u := by
      have h := (hsys.velocity i (Finset.mem_univ i) u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
      simpa using h
    have h3 := (h1.sub hXd).prodMk (h2.sub hVd)
    exact (hk0 ((γ u i).1 - X j u, (γ u i).2 - V j u)).hasFDerivAt.comp_hasDerivAt u h3
  have hI : ∀ i ∈ A.filter (fun i => entry i ≤ T), ∀ j ∈ S,
      IntervalIntegrable (fun u => fderiv ℝ k ((γ u i).1 - X j u, (γ u i).2 - V j u)
          ((γ u i).2 - X' j u, charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u))
        volume 0 T := fun i _ j hj =>
    cp_PC.intervalIntegrable_of (mx_cp_Dk hk (hcpP i j hj) (hcpW i j hj)) le_rfl hT.le le_rfl
  have hb1 := mx_b1 (A.filter (fun i => entry i ≤ T)) S T J₀ entry τ
    (fun i j u => k ((γ u i).1 - X j u, (γ u i).2 - V j u))
    (fun i j u => fderiv ℝ k ((γ u i).1 - X j u, (γ u i).2 - V j u)
          ((γ u i).2 - X' j u, charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u))
    (fun i hi j hj => ((hk.continuous.comp_continuousOn
      (((hx i).sub (hs.cont j hj).1).prodMk ((hv i).sub (hs.cont j hj).2)))))
    hd' hI (fun i hi => ⟨hent i (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩) hτ
  beta_reduce at hb1
  have hIu : ∀ u ∈ Icc 0 T, (A.filter (fun i => entry i ≤ T)).filter (fun i => entry i ≤ u) =
      Sparse.members A entry u := by
    intro u hu
    ext i
    simp only [Finset.mem_filter, Sparse.members]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans hu.2⟩, h2⟩
  have hLHS : ∑ j ∈ S, ∑ i ∈ A.filter (fun i => entry i ≤ τ j),
        (k (γ (τ j) i - (X j (τ j), V j (τ j))) - k (γ (entry i) i - (X j (entry i), V j (entry i)))) =
      ∑ j ∈ S, ∑ i ∈ (A.filter (fun i => entry i ≤ T)).filter (fun i => entry i ≤ τ j),
        (k ((γ (τ j) i).1 - X j (τ j), (γ (τ j) i).2 - V j (τ j)) -
          k ((γ (entry i) i).1 - X j (entry i), (γ (entry i) i).2 - V j (entry i))) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hI' : (A.filter (fun i => entry i ≤ T)).filter (fun i => entry i ≤ τ j) =
        A.filter (fun i => entry i ≤ τ j) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans (hτ j hj).2⟩, h2⟩
    rw [hI']
    rfl
  -- the pointwise identity of the integrands
  have hpt : ∀ u ∈ Icc 0 T, ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
        fderiv ℝ k ((γ u i).1 - X j u, (γ u i).2 - V j u)
          ((γ u i).2 - X' j u, charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u) =
      (∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
          fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
      - (∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
          fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u))
      + (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      + (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      + ∑ i ∈ Sparse.members A entry u,
          Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) := by
    intro u _
    have hstep : ∀ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
        fderiv ℝ k ((γ u i).1 - X j u, (γ u i).2 - V j u)
          ((γ u i).2 - X' j u, charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u) =
        (∑ j ∈ S.filter (fun j => u < τ j),
            fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u)
          - ∑ j ∈ S.filter (fun j => u < τ j),
            fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u))
        + Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2
            (charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) := by
      intro i _
      rw [mx_fam_Ag S k hk τ X V u, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact mx_term hk0 _ _ _ _ _
    rw [Finset.sum_congr rfl hstep]
    have hb2 : ∑ i ∈ Sparse.members A entry u, Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2
          (charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) =
        (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
        + (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
        + ∑ i ∈ Sparse.members A entry u,
          Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) := by
      have h := mx_b2 ζ P.ε (mx_fam S k τ X V u) (Sparse.members A entry u) (γ u)
      simp only [Finset.sum_add_distrib] at h
      exact h
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hb2]
    abel
  -- integrability of the five integrands
  have hW : ∀ i, cp_PC T (fun u => Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) := fun i =>
    cp_PC_smul (cp_PC_const (t := T) (charge N))
      (mx_cp_acc A entry i (c := fun l u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) (fun l => hcpF i l))
  have c1 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
      fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u)) :=
    mx_cp_mem_sum A entry (fun i u => ∑ j ∈ S.filter (fun j => u < τ j),
        fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
      (fun i _ => mx_cp_lt_sum S τ (fun j u => fderiv ℝ (fun x => k (x, (γ u i).2 - V j u))
          ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
        (fun j hj => mx_cp_fdx hk (cp_PC_sub (hcpX i) (hcpXj j hj)) (cp_PC_sub (hcpV i) (hcpVj j hj))
          (cp_PC_sub (hcpV i) (hcpXd j hj))))
  have c2 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
      fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u)) :=
    mx_cp_mem_sum A entry (fun i u => ∑ j ∈ S.filter (fun j => u < τ j),
        fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u))
      (fun i _ => mx_cp_lt_sum S τ (fun j u => fderiv ℝ (fun v => k ((γ u i).1 - X j u, v))
          ((γ u i).2 - V j u) (V' j u))
        (fun j hj => mx_cp_kA hk (cp_PC_sub (hcpX i) (hcpXj j hj)) (cp_PC_sub (hcpV i) (hcpVj j hj))
          (hcpVd j hj)))
  have c3 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2)
          (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) :=
    mx_cp_mem_pair A entry (fun i l u => (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2
        - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      (fun i _ l _ => cp_PC_sub
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX l) (hcpV i) (hcpW0 i l))
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX l) (hcpV l) (hcpW0 i l)))
  have c4 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
          (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) :=
    mx_cp_mem_pair A entry (fun i l u => (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2
        - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      (fun i _ l _ => cp_PC_sub
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX i) (hcpV i) (hcpW0 i l))
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX l) (hcpV i) (hcpW0 i l)))
  have c5 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u,
      Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i)) :=
    mx_cp_mem_sum A entry (fun i u => Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2
        (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i))
      (fun i _ => mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX i) (hcpV i) (hW i))
  have hI1 := cp_PC.intervalIntegrable_of c1 le_rfl hT.le le_rfl
  have hI2 := cp_PC.intervalIntegrable_of c2 le_rfl hT.le le_rfl
  have hI3 := cp_PC.intervalIntegrable_of c3 le_rfl hT.le le_rfl
  have hI4 := cp_PC.intervalIntegrable_of c4 le_rfl hT.le le_rfl
  have hI5 := cp_PC.intervalIntegrable_of c5 le_rfl hT.le le_rfl
  -- assembly
  rw [hLHS, hb1]
  have hcongr : (∫ u in (0 : ℝ)..T, ∑ i ∈ (A.filter (fun i => entry i ≤ T)).filter (fun i => entry i ≤ u),
        ∑ j ∈ S.filter (fun j => u < τ j), fderiv ℝ k ((γ u i).1 - X j u, (γ u i).2 - V j u)
          ((γ u i).2 - X' j u, charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u)) =
      ∫ u in (0 : ℝ)..T, ((∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
          fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
      - (∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
          fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u))
      + (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      + (∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
            (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
              (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      + ∑ i ∈ Sparse.members A entry u,
          Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hT.le] at hu
    beta_reduce
    rw [hIu u hu]
    exact hpt u hu
  rw [hcongr, intervalIntegral.integral_add ((((hI1.sub hI2).add hI3).add hI4)) hI5,
    intervalIntegral.integral_add (((hI1.sub hI2).add hI3)) hI4,
    intervalIntegral.integral_add (hI1.sub hI2) hI3, intervalIntegral.integral_sub hI1 hI2]
  rfl

/-- The five integrands of `mx_b3` are interval integrable on `[0, T]` (separate statement). -/
theorem mx_b3_int {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C₀ : ℝ} {Dd : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {T : ℝ} (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ Dd A entry γ T)
    (hent : ∀ i ∈ A, 0 ≤ entry i) (hT : 0 < T)
    {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos} (hs : mx_Src T S J₀ X V X' V')
    (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ) (hτ : ∀ j ∈ S, τ j ∈ Icc 0 T) :
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
      fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u)) volume 0 T ∧
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
      fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u)) volume 0 T ∧
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
      (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2)
        (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) volume 0 T ∧
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u, ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
      (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
        (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) volume 0 T ∧
    IntervalIntegrable (fun u => ∑ i ∈ Sparse.members A entry u,
      Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i)) volume 0 T := by
  have hsys := hd.system
  have hε : 0 < P.ε := hd.pos.2.1
  have hcore : Continuous (coreForce ζ P.ε) := cp_core_continuous hζ hε
  have hk0 : Differentiable ℝ k := hk.differentiable (by simp)
  have hx : ∀ i, ContinuousOn (fun u => (γ u i).1) (Icc 0 T) := fun i t ht =>
    (hsys.position i (Finset.mem_univ i) t ht).continuousWithinAt
  have hv : ∀ i, ContinuousOn (fun u => (γ u i).2) (Icc 0 T) := fun i t ht =>
    (hsys.velocity i (Finset.mem_univ i) t ht).continuousWithinAt
  have hcpX : ∀ i, cp_PC T (fun u => (γ u i).1) := fun i => cp_PC_of_continuousOn (hx i)
  have hcpV : ∀ i, cp_PC T (fun u => (γ u i).2) := fun i => cp_PC_of_continuousOn (hv i)
  have hcpXj : ∀ j ∈ S, cp_PC T (X j) := fun j hj => cp_PC_of_continuousOn (hs.cont j hj).1
  have hcpVj : ∀ j ∈ S, cp_PC T (V j) := fun j hj => cp_PC_of_continuousOn (hs.cont j hj).2
  have hcpXd : ∀ j ∈ S, cp_PC T (X' j) := fun j hj =>
    mx_cp_deriv (fun a b ha hab hb hdj => (hs.piece j hj a b ha hab hb hdj).1)
      (fun u hu huJ => (hs.deriv j hj u hu huJ).1)
  have hcpVd : ∀ j ∈ S, cp_PC T (V' j) := fun j hj =>
    mx_cp_deriv (fun a b ha hab hb hdj => (hs.piece j hj a b ha hab hb hdj).2)
      (fun u hu huJ => (hs.deriv j hj u hu huJ).2)
  have hcpF : ∀ i l, cp_PC T (fun u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) := fun i l =>
    cp_PC_of_continuousOn (hcore.comp_continuousOn ((hx i).sub (hx l)))
  have hcpW0 : ∀ i l, cp_PC T (fun u => charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) := fun i l =>
    cp_PC_smul (cp_PC_const (t := T) (charge N)) (hcpF i l)
  have hcpA : ∀ i, cp_PC T (fun u => charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) :=
    fun i => cp_PC_smul (cp_PC_const (t := T) (charge N))
      (cp_PC_sum (Finset.univ.erase i) (fun l u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1))
        (fun l _ => hcpF i l))
  have hcpP : ∀ i, ∀ j ∈ S, cp_PC T (fun u => ((γ u i).1 - X j u, (γ u i).2 - V j u)) := fun i j hj =>
    cp_PC_pair (cp_PC_sub (hcpX i) (hcpXj j hj)) (cp_PC_sub (hcpV i) (hcpVj j hj))
  have hcpW : ∀ i, ∀ j ∈ S, cp_PC T (fun u => ((γ u i).2 - X' j u,
      charge N • ∑ l ∈ Finset.univ.erase i, coreForce ζ P.ε ((γ u i).1 - (γ u l).1) - V' j u)) := fun i j hj =>
    cp_PC_pair (cp_PC_sub (hcpV i) (hcpXd j hj)) (cp_PC_sub (hcpA i) (hcpVd j hj))
  -- the telescoping identity (`mx_b1`)
  -- integrability of the five integrands
  have hW : ∀ i, cp_PC T (fun u => Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i) := fun i =>
    cp_PC_smul (cp_PC_const (t := T) (charge N))
      (mx_cp_acc A entry i (c := fun l u => coreForce ζ P.ε ((γ u i).1 - (γ u l).1)) (fun l => hcpF i l))
  have c1 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
      fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u)) :=
    mx_cp_mem_sum A entry (fun i u => ∑ j ∈ S.filter (fun j => u < τ j),
        fderiv ℝ (fun x => k (x, (γ u i).2 - V j u)) ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
      (fun i _ => mx_cp_lt_sum S τ (fun j u => fderiv ℝ (fun x => k (x, (γ u i).2 - V j u))
          ((γ u i).1 - X j u) ((γ u i).2 - X' j u))
        (fun j hj => mx_cp_fdx hk (cp_PC_sub (hcpX i) (hcpXj j hj)) (cp_PC_sub (hcpV i) (hcpVj j hj))
          (cp_PC_sub (hcpV i) (hcpXd j hj))))
  have c2 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u, ∑ j ∈ S.filter (fun j => u < τ j),
      fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u)) :=
    mx_cp_mem_sum A entry (fun i u => ∑ j ∈ S.filter (fun j => u < τ j),
        fderiv ℝ (fun v => k ((γ u i).1 - X j u, v)) ((γ u i).2 - V j u) (V' j u))
      (fun i _ => mx_cp_lt_sum S τ (fun j u => fderiv ℝ (fun v => k ((γ u i).1 - X j u, v))
          ((γ u i).2 - V j u) (V' j u))
        (fun j hj => mx_cp_kA hk (cp_PC_sub (hcpX i) (hcpXj j hj)) (cp_PC_sub (hcpV i) (hcpVj j hj))
          (hcpVd j hj)))
  have c3 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2)
          (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) :=
    mx_cp_mem_pair A entry (fun i l u => (Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2
        - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u l).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      (fun i _ l _ => cp_PC_sub
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX l) (hcpV i) (hcpW0 i l))
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX l) (hcpV l) (hcpW0 i l)))
  have c4 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u,
      ∑ l ∈ (Sparse.members A entry u).filter (fun l => i < l),
        (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2)
          (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1))) :=
    mx_cp_mem_pair A entry (fun i l u => (Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2
        - Work.Ag (mx_fam S k τ X V) u (γ u l).1 (γ u i).2) (charge N • coreForce ζ P.ε ((γ u i).1 - (γ u l).1)))
      (fun i _ l _ => cp_PC_sub
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX i) (hcpV i) (hcpW0 i l))
        (mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX l) (hcpV i) (hcpW0 i l)))
  have c5 : cp_PC T (fun u => ∑ i ∈ Sparse.members A entry u,
      Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2 (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i)) :=
    mx_cp_mem_sum A entry (fun i u => Work.Ag (mx_fam S k τ X V) u (γ u i).1 (γ u i).2
        (Work.acc ζ P.ε (Sparse.members A entry u) (γ u) i))
      (fun i _ => mx_cp_Ag S k hk τ X V hcpXj hcpVj (hcpX i) (hcpV i) (hW i))
  have hI1 := cp_PC.intervalIntegrable_of c1 le_rfl hT.le le_rfl
  have hI2 := cp_PC.intervalIntegrable_of c2 le_rfl hT.le le_rfl
  have hI3 := cp_PC.intervalIntegrable_of c3 le_rfl hT.le le_rfl
  have hI4 := cp_PC.intervalIntegrable_of c4 le_rfl hT.le le_rfl
  have hI5 := cp_PC.intervalIntegrable_of c5 le_rfl hT.le le_rfl
  exact ⟨hI1, hI2, hI3, hI4, hI5⟩

end Proofs

end ChaosF
