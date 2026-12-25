module

public import RieszChaos.ProofsB.Dense.LogStabilityBootstrap

/-! # Uniqueness from the logarithmic transport metric on an arbitrary common window -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Zero initial log difference propagates through any finite window.
No time continuity of an unbounded-space supremum is required. -/
theorem dense_log_transport_unique (g : ℝ→Phase→ℝ) (Φ : ℝ→Phase→Phase)
    {T K : ℝ} (hT : 0≤T) (hK : 0≤K)
    (honto : ∀ t∈Icc (0:ℝ) T,Function.Surjective (Φ t))
    (hinit : ∀ z,g 0 z=0)
    (hfinite : ∃ M : ℝ,∀ t∈Icc (0:ℝ) T,∀ z,|g t z|≤M)
    (B : ℝ→Phase→ℝ)
    (hDer : ∀ z,∀ t∈Icc (0:ℝ) T,
      HasDerivWithinAt (fun s=>g s (Φ s z)) (B t z) (Icc 0 T) t)
    (hB : ∀ t∈Icc (0:ℝ) T,∀ z,∀ M≥0,
      (∀ q,|g t q|≤M) → |B t z|≤K*M) :
    ∀ t∈Icc (0:ℝ) T,∀ z,g t z=0 := by
  let δ : ℝ := (2*(1+K))⁻¹
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδK : K*δ≤1/2 := by
    dsimp [δ]
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity : 0<2*(1+K))]
    linarith
  have hstep {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤T)
      (hsize : b-a≤δ) (hg : ∀ q,g a q=0) :
      ∀ t∈Icc a b,∀ z,g t z=0 := by
    let S := range (fun p : Icc a b × Phase=>|g p.1.1 p.2|)
    let M := sSup S
    have hsub : Icc a b⊆Icc 0 T := Icc_subset_Icc ha hb
    obtain ⟨R,hR⟩ := hfinite
    have hbd : BddAbove S := ⟨R,by
      rintro _ ⟨⟨t,z⟩,rfl⟩
      exact hR t (hsub t.2) z⟩
    have hMem (t : ℝ) (ht : t∈Icc a b) (z : Phase) : |g t z|∈S :=
      ⟨(⟨t,ht⟩,z),rfl⟩
    have hM (t : ℝ) (ht : t∈Icc a b) (z : Phase) : |g t z|≤M :=
      le_csSup hbd (hMem t ht z)
    have hM0 : 0≤M := (abs_nonneg _).trans (hM a ⟨le_rfl,hab⟩ 0)
    have hbnd (t : ℝ) (ht : t∈Icc a b) (z : Phase) : |g t z|≤M/2 := by
      obtain ⟨w,hw⟩ := honto t (hsub ht) z
      have hd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs=>(hDer w s (hsub hs)).mono hsub)
        (fun s hs=>by rw [Real.norm_eq_abs]; exact hB s (hsub hs) w M hM0 (hM s hs))
        ⟨le_rfl,hab⟩ ht
      rw [hw,hg,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hd
      refine hd.trans ?_
      calc
        (K*M)*(t-a) ≤ (K*M)*δ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
        _ = (K*δ)*M := by ring
        _ ≤ M/2 := (mul_le_mul_of_nonneg_right hδK hM0).trans_eq (by ring)
    have hsup : M≤M/2 := csSup_le ⟨_,hMem a ⟨le_rfl,hab⟩ 0⟩ (by
      rintro _ ⟨⟨t,z⟩,rfl⟩
      exact hbnd t t.2 z)
    intro t ht z
    exact abs_eq_zero.mp (le_antisymm ((hM t ht z).trans (by linarith)) (abs_nonneg _))
  let u (n : ℕ) := min T ((n:ℝ)*δ)
  have hu n : 0≤u n := le_min hT (by positivity)
  have huT n : u n≤T := min_le_left _ _
  have hincr n : u n≤u (n+1) := min_le_min le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ.le)
  have hwidth n : u (n+1)-u n≤δ := by
    by_cases hn : T≤(n:ℝ)*δ
    · have he : u n=T := min_eq_left hn
      linarith [huT (n+1)]
    · have he : u n=(n:ℝ)*δ := min_eq_right (le_of_not_ge hn)
      have h := min_le_right T (((n+1:ℕ):ℝ)*δ)
      have hn' : u (n+1)≤(n:ℝ)*δ+δ := by
        change min T (((n+1:ℕ):ℝ)*δ)≤_
        push_cast
        linarith [min_le_right T (((n:ℝ)+1)*δ)]
      linarith
  have h (n : ℕ) : ∀ t∈Icc (0:ℝ) (u n),∀ q,g t q=0 := by
    induction n with
    | zero =>
      have hz : u 0=0 := by simp [u,min_eq_right hT]
      intro t ht
      rw [hz] at ht
      rw [le_antisymm ht.2 ht.1]
      exact hinit
    | succ n ih =>
      intro t ht p
      by_cases ht₀ : t≤u n
      · exact ih t ⟨ht.1,ht₀⟩ p
      · exact hstep (hu n) (hincr n) (huT (n+1)) (hwidth n)
          (ih (u n) ⟨hu n,le_rfl⟩) t ⟨le_of_not_ge ht₀,ht.2⟩ p
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  have he : u n=T := min_eq_left ((div_lt_iff₀ hδ).mp hn).le
  simpa only [he] using h n

end RieszChaos.ProofsB
