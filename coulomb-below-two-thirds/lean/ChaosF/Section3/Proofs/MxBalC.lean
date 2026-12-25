module

public import ChaosF.Section3.Proofs.MxBalB

/-! # Part F, Section 3: the Hessian, third derivative and jump of the family of sources (FILE MxBalC, prefix `mx_`)

For a family `mx_fam S k τ X V` of sources (`mx_Src`), the velocity derivatives `Ag`, `Hg`, the
third derivative in `v`, the material derivative `DHg` and the jump `jump` of `Hg` are computed
term by term: `kA k x v := D_v k(x, v)`, `kH k x v := D_v² k(x, v)`. -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The velocity derivative `D_v k(x, v)`. -/
noncomputable def mx_kA (k : Phase → ℝ) (x v : Pos) : Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun v => k (x, v)) v

/-- The velocity Hessian `D_v² k(x, v)`. -/
noncomputable def mx_kH (k : Phase → ℝ) (x v : Pos) : Pos →L[ℝ] Pos →L[ℝ] ℝ :=
  fderiv ℝ (fun v => mx_kA k x v) v

/-- The phase derivative of `k`, restricted to the velocity directions. -/
noncomputable def mx_kAf (k : Phase → ℝ) (p : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ k p).comp (ContinuousLinearMap.inr ℝ Pos Pos)

/-- Partial derivative in the position variable of a map on the phase space. -/
lemma mx_fd_fst_gen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : Phase → G}
    (hΦ : Differentiable ℝ Φ) (a b w : Pos) :
    fderiv ℝ (fun x => Φ (x, b)) a w = fderiv ℝ Φ (a, b) (w, 0) := by
  have h1 : HasFDerivAt (fun x : Pos => (x, b)) ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos)) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
  have h2 := (hΦ (a, b)).hasFDerivAt.comp a h1
  rw [show (fun x => Φ (x, b)) = Φ ∘ (fun x : Pos => (x, b)) from rfl, h2.fderiv]
  simp

/-- Partial derivative in the velocity variable of a map on the phase space. -/
lemma mx_fd_snd_gen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : Phase → G}
    (hΦ : Differentiable ℝ Φ) (a b w : Pos) :
    fderiv ℝ (fun v => Φ (a, v)) b w = fderiv ℝ Φ (a, b) (0, w) := by
  have h1 : HasFDerivAt (fun v : Pos => (a, v)) ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  have h2 := (hΦ (a, b)).hasFDerivAt.comp b h1
  rw [show (fun v => Φ (a, v)) = Φ ∘ (fun v : Pos => (a, v)) from rfl, h2.fderiv]
  simp

/-- `kA` as a derivative of `kAf`. -/
lemma mx_kA_eq {k : Phase → ℝ} (hk : Differentiable ℝ k) (a v : Pos) :
    mx_kA k a v = mx_kAf k (a, v) := by
  ext w
  simp only [mx_kA, mx_kAf, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact mx_fd_snd hk a v w

lemma mx_kAf_cd {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
    ContDiff ℝ (⊤ : ℕ∞) (mx_kAf k) := by
  exact (hk.fderiv_right (by simp)).clm_comp contDiff_const

lemma mx_kH_eq {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (a b : Pos) :
    mx_kH k a b = (fderiv ℝ (mx_kAf k) (a, b)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hA : Differentiable ℝ (mx_kAf k) := (mx_kAf_cd hk).differentiable (by simp)
  have e : (fun v => mx_kA k a v) = fun v => mx_kAf k (a, v) :=
    funext fun v => mx_kA_eq (hk.differentiable (by simp)) a v
  show fderiv ℝ (fun v => mx_kA k a v) b = _
  rw [e]
  ext w
  rw [mx_fd_snd_gen hA a b w]
  simp

/-- The velocity Hessian is jointly smooth in `(x, v)`. -/
lemma mx_kH_cd {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => mx_kH k p.1 p.2) := by
  have e : (fun p : Phase => mx_kH k p.1 p.2) =
      fun p => (fderiv ℝ (mx_kAf k) p).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    funext p
    exact mx_kH_eq hk p.1 p.2
  rw [e]
  exact ((mx_kAf_cd hk).fderiv_right (by simp)).clm_comp contDiff_const

lemma mx_kA_diff {k : Phase → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (a : Pos) :
    Differentiable ℝ (fun v => mx_kA k a v) := by
  have e : (fun v => mx_kA k a v) = fun v => mx_kAf k (a, v) :=
    funext fun v => mx_kA_eq (hk.differentiable (by simp)) a v
  rw [e]
  exact ((mx_kAf_cd hk).differentiable (by simp)).comp (by fun_prop)

/-- Derivative of a shifted function `v ↦ F (v - b)`. -/
lemma mx_hasFDerivAt_shift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : Pos → G}
    (hF : Differentiable ℝ F) (b v : Pos) :
    HasFDerivAt (fun v' => F (v' - b)) (fderiv ℝ F (v - b)) v := by
  have h := (hF (v - b)).hasFDerivAt.comp v ((hasFDerivAt_id v).sub_const b)
  simp only [ContinuousLinearMap.comp_id, id_eq] at h
  exact h

/-- Chain rule along a pair of curves in `Pos` through a smooth map of the phase space. -/
lemma mx_chain_gen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : Phase → G}
    (hΦ : Differentiable ℝ Φ) {p q : ℝ → Pos} {p' q' a b : Pos}
    (hp : HasDerivAt p p' 0) (hq : HasDerivAt q q' 0) (ha : p 0 = a) (hb : q 0 = b) :
    HasDerivAt (fun h => Φ (p h, q h))
      (fderiv ℝ (fun x => Φ (x, b)) a p' + fderiv ℝ (fun y => Φ (a, y)) b q') 0 := by
  subst ha hb
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (p 0, q 0)) (p 0, q 0) := (hΦ _).hasFDerivAt
  have h2 : HasDerivAt (fun h => (p h, q h)) (p', q') 0 := hp.prodMk hq
  have h3 : HasDerivAt (fun h => Φ (p h, q h)) (fderiv ℝ Φ (p 0, q 0) (p', q')) 0 :=
    h1.comp_hasDerivAt 0 h2
  have h4 : fderiv ℝ Φ (p 0, q 0) (p', q') =
      fderiv ℝ (fun x => Φ (x, q 0)) (p 0) p' + fderiv ℝ (fun y => Φ (p 0, y)) (q 0) q' := by
    rw [mx_fd_fst_gen hΦ, mx_fd_snd_gen hΦ, ← map_add]
    congr 1
    simp
  rw [h4] at h3
  exact h3

/-- Finite sums of derivatives with a generic normed codomain. -/
lemma mx_hasDerivAt_sum_gen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}
    (s : Finset ι) {A : ι → ℝ → G} {A' : ι → G} {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun y => ∑ i ∈ s, A i y) (∑ i ∈ s, A' i) x :=
  HasDerivAt.fun_sum h

/-- Finite sums of limits with a generic normed codomain. -/
lemma mx_tendsto_sum_gen {G : Type*} [NormedAddCommGroup G] {ι : Type*} {l : Filter ℝ}
    (s : Finset ι) {f : ι → ℝ → G} {a : ι → G} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun b => ∑ i ∈ s, f i b) l (𝓝 (∑ i ∈ s, a i)) :=
  tendsto_finsetSum s h

/-- The derivative of a family of sources in the velocity variable. -/
lemma mx_fam_Ag_clm (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x v : Pos) :
    Work.Ag (mx_fam S k τ X V) u x v =
      ∑ j ∈ S.filter (fun j => u < τ j), mx_kA k (x - X j u) (v - V j u) := by
  ext w
  have hsum : ∀ (t : Finset (Fin N)) (L : Fin N → (Pos →L[ℝ] ℝ)), (∑ j ∈ t, L j) w = ∑ j ∈ t, L j w :=
    fun t L => map_sum (ContinuousLinearMap.apply ℝ ℝ w) L t
  rw [mx_fam_Ag S k hk τ X V u x v w, hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (mx_fd_snd (hk.differentiable (by simp)) _ _ _).symm

/-- The velocity Hessian of the family of sources. -/
theorem mx_fam_Hg (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x v : Pos) :
    Work.Hg (mx_fam S k τ X V) u x v =
      ∑ j ∈ S.filter (fun j => u < τ j), mx_kH k (x - X j u) (v - V j u) := by
  unfold Work.Hg
  have e : (fun v' => Work.Ag (mx_fam S k τ X V) u x v') =
      fun v' => ∑ j ∈ S.filter (fun j => u < τ j), mx_kA k (x - X j u) (v' - V j u) := by
    funext v'
    exact mx_fam_Ag_clm S k hk τ X V u x v'
  rw [e]
  have hs : HasFDerivAt (fun v' => ∑ j ∈ S.filter (fun j => u < τ j), mx_kA k (x - X j u) (v' - V j u))
      (∑ j ∈ S.filter (fun j => u < τ j), mx_kH k (x - X j u) (v - V j u)) v := by
    refine HasFDerivAt.fun_sum (fun j _ => ?_)
    exact mx_hasFDerivAt_shift (mx_kA_diff hk _) (V j u) v
  exact hs.fderiv

/-- The third velocity derivative of the family of sources is bounded by the sum of the third
derivatives of the individual terms. -/
theorem mx_fam_D3 (S : Finset (Fin N)) (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    (X V : Fin N → ℝ → Pos) (u : ℝ) (x v : Pos) :
    ‖iteratedFDeriv ℝ 3 (fun v => mx_fam S k τ X V u (x, v)) v‖ ≤
      ∑ j ∈ S.filter (fun j => u < τ j), ‖iteratedFDeriv ℝ 3 (fun w => k (x - X j u, w)) (v - V j u)‖ := by
  have hf : ∀ j ∈ S.filter (fun j => u < τ j),
      ContDiff ℝ (⊤ : ℕ∞) (fun w : Pos => k (x - X j u, w - V j u)) := fun j _ =>
    hk.comp (by fun_prop)
  have key := iteratedFDeriv_sum (𝕜 := ℝ) (i := 3) (u := S.filter (fun j => u < τ j))
    (f := fun j (w : Pos) => k (x - X j u, w - V j u)) (fun j hj => (hf j hj).of_le (by simp))
  have e : (fun v => mx_fam S k τ X V u (x, v)) =
      fun w => ∑ j ∈ S.filter (fun j => u < τ j), k (x - X j u, w - V j u) := rfl
  rw [e, key, Finset.sum_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  exact congrArg norm (iteratedFDeriv_comp_sub (f := fun w : Pos => k (x - X j u, w)) 3 (V j u) v)

/-- The material derivative of the velocity Hessian, away from the jump and end times. -/
theorem mx_fam_DHg {T : ℝ} {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos}
    (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    {u : ℝ} (hu : u ∈ Ioo 0 T) (hnu : u ∉ J₀ ∪ S.image τ) (x v : Pos) :
    Work.DHg (mx_fam S k τ X V) u x v =
      ∑ j ∈ S.filter (fun j => u < τ j),
        (fderiv ℝ (fun x => mx_kH k x (v - V j u)) (x - X j u) (v - X' j u) -
          fderiv ℝ (fun v => mx_kH k (x - X j u) v) (v - V j u) (V' j u)) := by
  have hd := hs.deriv
  have huJ : u ∉ J₀ := fun h => hnu (Finset.mem_union_left _ h)
  have hnτ : ∀ j ∈ S, τ j ≠ u := fun j hj h =>
    hnu (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, h⟩))
  have hev : (fun h : ℝ => Work.Hg (mx_fam S k τ X V) (u + h) (x + h • v) v) =ᶠ[𝓝 0]
      (fun h : ℝ => ∑ j ∈ S.filter (fun j => u < τ j), mx_kH k (x + h • v - X j (u + h)) (v - V j (u + h))) := by
    have hpv : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ j ∈ S, (u + h < τ j ↔ u < τ j) := by
      refine (eventually_all_finset S).2 (fun j hj => ?_)
      rcases lt_or_gt_of_ne (hnτ j hj) with h | h
      · have h' : ∀ᶠ y in 𝓝 (0 : ℝ), τ j < u + y :=
          continuousAt_const.eventually_lt (continuousAt_const.add continuousAt_id) (by simpa using h)
        filter_upwards [h'] with y hy
        exact iff_of_false (lt_asymm hy) (lt_asymm h)
      · have h' : ∀ᶠ y in 𝓝 (0 : ℝ), u + y < τ j :=
          (continuousAt_const.add continuousAt_id).eventually_lt continuousAt_const (by simpa using h)
        filter_upwards [h'] with y hy
        exact iff_of_true hy h
    filter_upwards [hpv] with h hh
    rw [mx_fam_Hg S k hk τ X V (u + h) (x + h • v) v, Finset.filter_congr (fun j hj => hh j hj)]
  unfold Work.DHg
  rw [hev.deriv_eq]
  have hterm : ∀ j ∈ S.filter (fun j => u < τ j),
      HasDerivAt (fun h : ℝ => mx_kH k (x + h • v - X j (u + h)) (v - V j (u + h)))
        (fderiv ℝ (fun x => mx_kH k x (v - V j u)) (x - X j u) (v - X' j u) -
          fderiv ℝ (fun v => mx_kH k (x - X j u) v) (v - V j u) (V' j u)) 0 := by
    intro j hj
    have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
    have hX0 := (hd j hjS u hu huJ).1
    have hV0 := (hd j hjS u hu huJ).2
    have hXh : HasDerivAt (fun h : ℝ => X j (u + h)) (X' j u) 0 :=
      HasDerivAt.comp_const_add (f := X j) u 0 (by rw [add_zero]; exact hX0)
    have hVh : HasDerivAt (fun h : ℝ => V j (u + h)) (V' j u) 0 :=
      HasDerivAt.comp_const_add (f := V j) u 0 (by rw [add_zero]; exact hV0)
    have hp : HasDerivAt (fun h : ℝ => x + h • v - X j (u + h)) (v - X' j u) 0 := by
      have h1 : HasDerivAt (fun h : ℝ => x + h • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact h1.sub hXh
    have hq : HasDerivAt (fun h : ℝ => v - V j (u + h)) (-V' j u) 0 := hVh.const_sub v
    have h := mx_chain_gen (Φ := fun p : Phase => mx_kH k p.1 p.2)
      ((mx_kH_cd hk).differentiable (by simp)) (a := x - X j u) (b := v - V j u) hp hq (by simp) (by simp)
    rw [map_neg, ← sub_eq_add_neg] at h
    exact h
  exact (mx_hasDerivAt_sum_gen (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _ hterm).deriv

/-- The jump of the velocity Hessian of the family of sources at an interior time. -/
theorem mx_fam_jump {T : ℝ} {S : Finset (Fin N)} {J₀ : Finset ℝ} {X V X' V' : Fin N → ℝ → Pos}
    (hs : mx_Src T S J₀ X V X' V') (k : Phase → ℝ) (hk : ContDiff ℝ (⊤ : ℕ∞) k) (τ : Fin N → ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x v : Pos) :
    Work.jump (mx_fam S k τ X V) t x v =
      -∑ j ∈ S.filter (fun j => t = τ j), mx_kH k (x - X j t) (v - V j t) := by
  have hK : Continuous (fun p : Phase => mx_kH k p.1 p.2) := (mx_kH_cd hk).continuous
  have hcont : ∀ j ∈ S, ContinuousAt (fun u => mx_kH k (x - X j u) (v - V j u)) t := by
    intro j hj
    have hXc : ContinuousAt (X j) t := (hs.cont j hj).1.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hVc : ContinuousAt (V j) t := (hs.cont j hj).2.continuousAt (Icc_mem_nhds ht.1 ht.2)
    exact hK.continuousAt.comp ((continuousAt_const.sub hXc).prodMk (continuousAt_const.sub hVc))
  have hR : Tendsto (fun u => Work.Hg (mx_fam S k τ X V) u x v) (𝓝[>] t)
      (𝓝 (∑ j ∈ S.filter (fun j => t < τ j), mx_kH k (x - X j t) (v - V j t))) := by
    have hlim : Tendsto (fun u => ∑ j ∈ S.filter (fun j => t < τ j), mx_kH k (x - X j u) (v - V j u))
        (𝓝[>] t) (𝓝 (∑ j ∈ S.filter (fun j => t < τ j), mx_kH k (x - X j t) (v - V j t))) :=
      mx_tendsto_sum_gen (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _ (fun j hj =>
        ((hcont j (Finset.mem_filter.1 hj).1).tendsto).mono_left nhdsWithin_le_nhds)
    refine hlim.congr' ?_
    have hev : ∀ᶠ u in 𝓝[>] t, ∀ j ∈ S, (u < τ j ↔ t < τ j) := by
      refine (eventually_all_finset S).2 (fun j _ => ?_)
      rcases lt_or_ge t (τ j) with h | h
      · have h' : ∀ᶠ u in 𝓝 t, u < τ j := continuousAt_id.eventually_lt continuousAt_const h
        filter_upwards [nhdsWithin_le_nhds h'] with u hu
        exact iff_of_true hu h
      · exact eventually_nhdsWithin_of_forall (fun u hu =>
          iff_of_false (not_lt.2 (h.trans (mem_Ioi.1 hu).le)) (not_lt.2 h))
    filter_upwards [hev] with u hu
    rw [mx_fam_Hg S k hk τ X V u x v, Finset.filter_congr (fun j hj => (hu j hj).symm)]
  have hL : Tendsto (fun u => Work.Hg (mx_fam S k τ X V) u x v) (𝓝[<] t)
      (𝓝 (∑ j ∈ S.filter (fun j => t ≤ τ j), mx_kH k (x - X j t) (v - V j t))) := by
    have hlim : Tendsto (fun u => ∑ j ∈ S.filter (fun j => t ≤ τ j), mx_kH k (x - X j u) (v - V j u))
        (𝓝[<] t) (𝓝 (∑ j ∈ S.filter (fun j => t ≤ τ j), mx_kH k (x - X j t) (v - V j t))) :=
      mx_tendsto_sum_gen (G := Pos →L[ℝ] Pos →L[ℝ] ℝ) _ (fun j hj =>
        ((hcont j (Finset.mem_filter.1 hj).1).tendsto).mono_left nhdsWithin_le_nhds)
    refine hlim.congr' ?_
    have hev : ∀ᶠ u in 𝓝[<] t, ∀ j ∈ S, (u < τ j ↔ t ≤ τ j) := by
      refine (eventually_all_finset S).2 (fun j _ => ?_)
      rcases le_or_gt t (τ j) with h | h
      · exact eventually_nhdsWithin_of_forall (fun u hu =>
          iff_of_true (lt_of_lt_of_le (mem_Iio.1 hu) h) h)
      · have h' : ∀ᶠ u in 𝓝 t, τ j < u := continuousAt_const.eventually_lt continuousAt_id h
        filter_upwards [nhdsWithin_le_nhds h'] with u hu
        exact iff_of_false (lt_asymm hu) (not_le.2 h)
    filter_upwards [hev] with u hu
    rw [mx_fam_Hg S k hk τ X V u x v, Finset.filter_congr (fun j hj => (hu j hj).symm)]
  have hsplit : ∑ j ∈ S.filter (fun j => t ≤ τ j), mx_kH k (x - X j t) (v - V j t) =
      ∑ j ∈ S.filter (fun j => t < τ j), mx_kH k (x - X j t) (v - V j t) +
        ∑ j ∈ S.filter (fun j => t = τ j), mx_kH k (x - X j t) (v - V j t) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy t (τ j) with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [not_le.2 h, not_lt.2 h.le, h.ne']
  unfold Work.jump
  rw [hR.limUnder_eq, hL.limUnder_eq, hsplit]
  abel

end Proofs

end ChaosF
