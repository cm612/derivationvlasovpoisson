module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxBalB
public import ChaosF.Section3.Proofs.MxBalC
public import ChaosF.Section3.Proofs.MxBalA2

/-! # Part F, Section 3: the permanent velocity test, the algebra (FILE MxPermC1, prefix `mxc_`)

* `mxc_pair_split`: `pairDiff - spaceDiff` is the integrand of `Work.Zv` (pointwise).
* `mxc_zv_eq`, `mxc_zv_int`: its integral is `Work.Zv`, and it is integrable (`mx_b3_int`).
* jumps of the family `mx_fam S k (fun _ => T) X V` of all sources with end time `T`:
  zero at the times `u ∈ [0,T]`, `u ≠ T`, and bounded by the bound of `Hg` at `T`
  (`mxc_jump_all`, `mxc_jump_sum`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

theorem mxc_sub_apply (A B : Pos →L[ℝ] ℝ) (F : Pos) : (A - B) F = A F - B F := rfl

/-- `pairDiff - spaceDiff` is the summand of `Work.Zv` (pointwise in `u`). -/
theorem mxc_pair_split (x : mx_Par N) (g : ℝ → Phase → ℝ) (u : ℝ) :
    x.pairDiff g u - x.spaceDiff g u =
      ∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
        (Work.Ag g u (x.D.γ u l).1 (x.D.γ u i).2 - Work.Ag g u (x.D.γ u l).1 (x.D.γ u l).2)
          (charge N • coreForce x.D.ζ x.D.ε ((x.D.γ u i).1 - (x.D.γ u l).1)) := by
  unfold mx_Par.pairDiff mx_Par.spaceDiff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mxc_sub_apply]
  ring

/-- The integral of `pairDiff - spaceDiff` is `Work.Zv`. -/
theorem mxc_zv_eq (ζ : ℝ → ℝ) (x : mx_Par N) (hz : x.D.ζ = ζ) (M : ℕ) :
    ∫ u in (0 : ℝ)..x.t, (x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u) =
      Work.Zv ζ x.pars x.A (x.H.entry x.D) x.D.γ x.t (x.gP M) := by
  subst hz
  unfold Work.Zv Work.pairs
  congr 1
  funext u
  rw [mxc_pair_split]
  rfl

/-- Integrability of `pairDiff - spaceDiff` (the third conjunct of `mx_b3_int`). -/
theorem mxc_zv_int {ζ : ℝ → ℝ} (x : mx_Par N) (hz : x.D.ζ = ζ) (hζ : Cutoff ζ) (M : ℕ)
    {Δ C₀ : ℝ} (hd : Work.Data ζ x.pars Δ C₀ 3 x.A (x.H.entry x.D) x.D.γ x.t)
    (hent : ∀ i ∈ x.A, 0 ≤ x.H.entry x.D i) (hT : 0 < x.t)
    {X' V' : Fin N → ℝ → Pos} (hs : mx_Src x.t x.J (x.J.image x.σ) x.X x.V X' V')
    (hk : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_gs x.vs (sc eW N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2)) :
    IntervalIntegrable (fun u => x.pairDiff (x.gP M) u - x.spaceDiff (x.gP M) u) volume 0 x.t := by
  subst hz
  have h3 := (mx_b3_int hζ hd hent hT hs _ hk (fun _ => x.t) (fun j _ => ⟨hT.le, le_rfl⟩)).2.2.1
  convert h3 using 1
  funext u
  rw [mxc_pair_split]
  rfl

/-! ### The jumps of the family of sources with common end time `T` -/

section Jumps

variable {T : ℝ} {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos}

/-- For `u < T` every source is present: `Hg` is the plain sum. -/
theorem mxc_Hg_lt (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) {u : ℝ} (hu : u < T) (x v : Pos) :
    Work.Hg (mx_fam S k (fun _ => T) X V) u x v = ∑ j ∈ S, mx_kH k (x - X j u) (v - V j u) := by
  rw [mx_fam_Hg S k hk (fun _ => T) X V u x v]
  simp [hu]

/-- For `u ≥ T` no source is present: `Hg` vanishes. -/
theorem mxc_Hg_ge (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) {u : ℝ} (hu : T ≤ u) (x v : Pos) :
    Work.Hg (mx_fam S k (fun _ => T) X V) u x v = 0 := by
  rw [mx_fam_Hg S k hk (fun _ => T) X V u x v]
  simp [not_lt.2 hu]

/-- Continuity within `[0,T]` of the plain sum of the sources. -/
theorem mxc_F_cont (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (x v : Pos) {s : ℝ} (hs' : s ∈ Icc 0 T) :
    ContinuousWithinAt (fun u => ∑ j ∈ S, mx_kH k (x - X j u) (v - V j u)) (Icc 0 T) s := by
  have hK : Continuous (fun p : Phase => mx_kH k p.1 p.2) := (mx_kH_cd hk).continuous
  unfold ContinuousWithinAt
  refine mx_tendsto_sum_gen (f := fun j u => mx_kH k (x - X j u) (v - V j u)) S fun j hj => ?_
  have hXc : ContinuousWithinAt (X j) (Icc 0 T) s := (hs.cont j hj).1.continuousWithinAt hs'
  have hVc : ContinuousWithinAt (V j) (Icc 0 T) s := (hs.cont j hj).2.continuousWithinAt hs'
  exact hK.continuousAt.comp_continuousWithinAt
    ((continuousWithinAt_const.sub hXc).prodMk (continuousWithinAt_const.sub hVc))

/-- A limit of norms bounded eventually is bounded (generic normed codomain). -/
theorem mxc_norm_le_of_tendsto {G : Type*} [NormedAddCommGroup G] {l : Filter ℝ} [NeBot l]
    {f : ℝ → G} {L : G} {C : ℝ} (h : Tendsto f l (𝓝 L)) (hb : ∀ᶠ u in l, ‖f u‖ ≤ C) : ‖L‖ ≤ C :=
  le_of_tendsto h.norm hb

theorem mxc_Icc_nhdsGT (hT : 0 < T) : Icc 0 T ∈ 𝓝[>] (0 : ℝ) :=
  mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self

theorem mxc_Icc_nhdsLT (hT : 0 < T) : Icc 0 T ∈ 𝓝[<] T :=
  mem_of_superset (Ioo_mem_nhdsLT hT) Ioo_subset_Icc_self

/-- The jump at an interior time `τ' ≠ T` vanishes. -/
theorem mxc_jump_mid (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    {τ' : ℝ} (ht : τ' ∈ Ioo 0 T) (hne : τ' ≠ T) (x v : Pos) :
    Work.jump (mx_fam S k (fun _ => T) X V) τ' x v = 0 := by
  rw [mx_fam_jump hs k hk (fun _ => T) ht x v]
  have e : ∑ j ∈ S.filter (fun j => τ' = (fun _ => T) j), mx_kH k (x - X j τ') (v - V j τ') = 0 := by
    simp [hne]
  rw [e]
  exact ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun w' => by simp

/-- The jump at the initial time `0` vanishes (the sources are constant for `u ≤ 0`). -/
theorem mxc_jump_zero (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hX0 : ∀ j, ∀ u, u ≤ 0 → X j u = X j 0) (hV0 : ∀ j, ∀ u, u ≤ 0 → V j u = V j 0)
    (hT : 0 < T) (x v : Pos) :
    Work.jump (mx_fam S k (fun _ => T) X V) 0 x v = 0 := by
  unfold Work.jump
  have hL : Tendsto (fun u => Work.Hg (mx_fam S k (fun _ => T) X V) u x v) (𝓝[<] (0 : ℝ))
      (𝓝 (∑ j ∈ S, mx_kH k (x - X j 0) (v - V j 0))) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u < 0 := hu
    rw [mxc_Hg_lt k hk (hu'.trans hT) x v]
    exact Finset.sum_congr rfl fun j _ => by rw [hX0 j u hu'.le, hV0 j u hu'.le]
  have hR : Tendsto (fun u => Work.Hg (mx_fam S k (fun _ => T) X V) u x v) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j ∈ S, mx_kH k (x - X j 0) (v - V j 0))) := by
    have hc := mxc_F_cont hs k hk x v (s := 0) ⟨le_rfl, hT.le⟩
    refine Tendsto.congr' ?_ (hc.tendsto.mono_left (nhdsWithin_le_of_mem (mxc_Icc_nhdsGT hT)))
    filter_upwards [Ioo_mem_nhdsGT hT] with u hu
    exact (mxc_Hg_lt k hk hu.2 x v).symm
  rw [hR.limUnder_eq, hL.limUnder_eq]
  exact sub_self (∑ j ∈ S, mx_kH k (x - X j 0) (v - V j 0))

/-- The jump at the final time `T`: the left limit is bounded by `Cg`, the right limit is zero. -/
theorem mxc_jump_end (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (hT : 0 < T) (x v : Pos) {Cg : ℝ}
    (hbd : ∀ u ∈ Ioo 0 T, ‖Work.Hg (mx_fam S k (fun _ => T) X V) u x v‖ ≤ Cg) :
    ‖Work.jump (mx_fam S k (fun _ => T) X V) T x v‖ ≤ Cg := by
  have hc := mxc_F_cont hs k hk x v (s := T) ⟨hT.le, le_rfl⟩
  have hL : Tendsto (fun u => Work.Hg (mx_fam S k (fun _ => T) X V) u x v) (𝓝[<] T)
      (𝓝 (∑ j ∈ S, mx_kH k (x - X j T) (v - V j T))) := by
    refine Tendsto.congr' ?_ (hc.tendsto.mono_left (nhdsWithin_le_of_mem (mxc_Icc_nhdsLT hT)))
    filter_upwards [Ioo_mem_nhdsLT hT] with u hu
    exact (mxc_Hg_lt k hk hu.2 x v).symm
  have hR : Tendsto (fun u => Work.Hg (mx_fam S k (fun _ => T) X V) u x v) (𝓝[>] T) (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (mxc_Hg_ge k hk (le_of_lt hu) x v).symm
  have key : Work.jump (mx_fam S k (fun _ => T) X V) T x v = -∑ j ∈ S, mx_kH k (x - X j T) (v - V j T) := by
    unfold Work.jump
    rw [hR.limUnder_eq, hL.limUnder_eq]
    exact zero_sub (∑ j ∈ S, mx_kH k (x - X j T) (v - V j T))
  have hneg : ‖-(∑ j ∈ S, mx_kH k (x - X j T) (v - V j T))‖ = ‖∑ j ∈ S, mx_kH k (x - X j T) (v - V j T)‖ :=
    norm_neg (∑ j ∈ S, mx_kH k (x - X j T) (v - V j T))
  rw [key, hneg]
  refine mxc_norm_le_of_tendsto (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) hL ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with u hu
  exact hbd u ⟨hu.1, hu.2⟩

end Jumps

end ChaosF.Proofs
