module

public import RieszChaos.ProofsB.SignCore.SgeChainLine

/-! # Uniform interpolation in arbitrary mixed coordinate directions -/
@[expose] public section

namespace RieszChaos.ProofsB

open Set Metric

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The bound uses the same high order on each line. In particular the
power lost is δ per derivative, including for repeated coordinates. -/
theorem sge_mixed_bound (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (δ A : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ A →
      ∀ (d : I → X), (∀ c, ‖d c‖ ≤ 1) → ∀ (F : List I → X → ℝ) (x : X),
      let B := closedBall x ((k:ℝ) * (3^M * δ))
      (∀ l : List I, l.length < M+k → ∀ z ∈ B, DifferentiableAt ℝ (F l) z ∧
        ∀ c, fderiv ℝ (F l) z (d c) = F (c :: l) z) →
      (∀ z ∈ B, |F [] z| ≤ A) →
      (∀ l : List I, M ≤ l.length → l.length ≤ M+k → ∀ z ∈ B, δ^M * |F l z| ≤ A) →
      ∀ ds : List I, ds.length = k → δ^k * |F ds x| ≤ C * A := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro δ A hδ hu hA d hd F x B h hb ht ds hds
    have hz : x ∈ B := mem_closedBall_self (by positivity)
    simpa [List.length_eq_zero_iff.mp hds] using hb x hz
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨L,hL,hl⟩ := sge_chain_bound M 1 hM
    refine ⟨max 1 (L*C), le_max_left _ _, ?_⟩
    intro δ A hδ hu hA d hd F x B h hb ht ds hds
    cases ds with
    | nil => simp at hds
    | cons c ds =>
      have he : ds.length = k := Nat.succ.inj hds
      let r := 3^M * δ
      let γ := fun t : ℝ => x + t • δ • d c
      have hin {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3^M)) : γ t ∈ closedBall x r :=
        sge_ball_segment (hd c) ht hδ.le
      have hs {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3^M)) :
          closedBall (γ t) ((k:ℝ)*r) ⊆ B := by
        intro z hz
        rw [mem_closedBall] at hz
        have ht' := mem_closedBall.mp (hin ht)
        change dist z x ≤ ((k+1:ℕ) : ℝ) * r
        push_cast
        exact (dist_triangle z (γ t) x).trans ((add_le_add hz ht').trans_eq (by ring))
      have hγ {t : ℝ} (ht : t ∈ Icc (0:ℝ) (3^M)) : γ t ∈ B :=
        hs ht (mem_closedBall_self (by unfold r; positivity))
      let u (j : ℕ) (t : ℝ) := δ^j * F (List.replicate j c ++ ds) (γ t)
      have hline : ∀ j < M, ∀ t ∈ Icc (0:ℝ) (3^M), HasDerivAt (u j) (u (j+1) t) t := by
        intro j hj t ht'
        exact sge_chain_line (d := d) (F := F) (c := c) (ds := ds)
          (fun l hl' => (h l (by omega) _ (hγ ht')).1)
          (fun l hl' => (h l (by omega) _ (hγ ht')).2 c)
      have hC' : 0 ≤ C := zero_le_one.trans hC
      have h0 : ∀ t ∈ Icc (0:ℝ) (3^M), |u 0 t| ≤ C * A / δ^k := by
        intro t ht'
        have hrec := hc δ A hδ hu hA d hd F (γ t)
          (fun l hlen z hz => h l (by omega) z (hs ht' hz))
          (fun z hz => hb z (hs ht' hz))
          (fun l h1 h2 z hz => ht l h1 (by omega) z (hs ht' hz)) ds he
        rw [le_div_iff₀ (by positivity), mul_comm]
        simpa [u] using hrec
      have htop : ∀ t ∈ Icc (0:ℝ) (3^M), |u M t| ≤ C * A / δ^k := by
        intro t ht'
        have htop' := ht (List.replicate M c ++ ds) (by simp)
          (by simp [he]) _ (hγ ht')
        unfold u
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ^M)]
        exact htop'.trans ((le_mul_of_one_le_left hA hC).trans
          (le_div_self (by positivity) (by positivity) (pow_le_one₀ hδ.le hu)))
      have hfin := hl _ (by positivity) u hline h0 htop 0 ⟨le_rfl,by positivity⟩
      simp [u, γ, abs_mul, abs_of_pos hδ] at hfin
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 (L*C)) hA)
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hfin
      rw [pow_succ]
      linarith only [hfin]

#print axioms sge_mixed_bound

end RieszChaos.ProofsB
