module

public import RieszChaos.ProofsB.Dense.SparseWindowSequence
public import RieszChaos.ProofsB.Dense.ContinuousGridSeries

/-! # A single supported smooth grid family with all sparse mesh inequalities -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set
open scoped Topology

set_option maxHeartbeats 900000 in
/-- Exact local geometric data, before any Fisher or posterior estimate.
The same room-small perturbations and index sequence serve all times. -/
structure DenseLocalGridConstruction (A R : ℝ) (u : CbSmoothProfile) (V₀ : Set CbSmoothProfile)
    (k : ℕ→ℕ) (r : ℕ→ℝ) (D : ℝ) where
  V : Set CbSmoothProfile
  openV : IsOpen V
  zeroV : (0:CbSmoothProfile)∈V
  subV : V⊆V₀
  stays : ∀ v∈V,u+v∈profileOA A
  s : ℕ→ℕ
  hs : StrictMono s
  m : ℕ→ℕ
  hm : ∀ j,2≤m j
  a : ℕ→ℝ
  apos : ∀ j,0<a j
  asmall : ∀ j,a j≤(m j:ℝ)^(-(D+j+1))
  perturb : DenseGridParams R m→CbSmoothProfile
  perturb_eq : perturb=denseGridSeries R m hm a
  continuous_perturb : Continuous perturb
  perturb_mem : ∀ p,perturb p∈V
  population : ∀ j, 2≤s j ∧ k (s j)≤s j ∧ 1≤r (s j)
  mesh : ∀ j,(m j:ℝ)≤(s j:ℝ)^((1:ℝ)/10000) ∧
    (s j:ℝ)^(-(1:ℝ)/100)≤a j ∧ Real.log (m j:ℝ)≤denseRN k (s j)/6 ∧
      ((j:ℝ)+1)^2*r (s j)≤Real.log (m j:ℝ)

private theorem dense_shift_dependent_extend {E : ℕ → Type*} [∀ j, Zero (E j)]
    (n : ℕ) (p : ∀ j, E (j+n)) : ∃ q : ∀ j, E j, ∀ j, q (j+n) = p j := by
  let q (l : ℕ) : E l := if hl : n≤l then
    cast (congrArg E (Nat.sub_add_cancel hl)) (p (l-n))
    else 0
  refine ⟨q, fun j => ?_⟩
  dsimp only [q]
  rw [dif_pos (by omega : n≤j+n)]
  have hcast (i j : ℕ) (H : i=j) :
      cast (congrArg (fun i=>E (i+n)) H) (p i)=p j := by cases H; rfl
  exact hcast ((j+n)-n) j (Nat.add_sub_cancel_right j n)

private theorem dense_tail_membership_shift {E : ℕ → Type*} [∀ j, Zero (E j)]
    (f : ∀ j, E j → CbSmoothProfile) (n : ℕ) (V : Set CbSmoothProfile)
    (hV : ∀ p : ∀ j, E j, (∑' j,f (j+n) (p (j+n))) ∈ V)
    (p : ∀ j, E (j+n)) : (∑' j,f (j+n) (p j)) ∈ V := by
  obtain ⟨q,hq⟩ := dense_shift_dependent_extend n p
  have he : (∑' j, f (j+n) (q (j+n))) = ∑' j, f (j+n) (p j) :=
    tsum_congr fun j => congrArg (f (j+n)) (hq j)
  rw [← he]
  exact hV q

set_option maxHeartbeats 2500000 in
/-- Omit finitely many dyadic blocks to keep every parameter vector
inside a prescribed perturbation neighbourhood. -/
theorem dense_local_grid_construction {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    (hu : u∈profileOA A) (hV₀ : IsOpen V₀) (h0 : (0:CbSmoothProfile)∈V₀)
    (k : ℕ→ℕ) (r : ℕ→ℝ) (hk : ∀ N,k N≤N)
    (hfrac : Tendsto (fun N : ℕ=>(k N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hr : ∀ᶠ N in atTop,1≤r N)
    (hrat : Tendsto (fun N=>r N/denseRN k N) atTop (𝓝 0)) {D : ℝ} (hD : 0≤D) :
    Nonempty (DenseLocalGridConstruction A R u V₀ k r D) := by
  obtain ⟨V,hV,hz,hsub,hstay⟩ := exists_open_perturbation_neighbourhood hu hV₀ h0
  obtain ⟨s,h,hs,hh,H⟩ := dense_sparse_window_sequence k r hk hfrac hr hrat hD
  let m (j : ℕ) := (2^h j:ℕ)
  let a (j : ℕ) := (m j:ℝ)^(-(D+(j:ℝ)+1))
  have hm (j : ℕ) : 2≤m j :=
    Nat.pow_le_pow_right (by omega : 0<2) (H j).2.1
  have ha (j : ℕ) : 0<a j := by
    have : (0:ℝ)<m j := by exact_mod_cast (show 0<m j from (by decide : 0<2).trans_le (hm j))
    unfold a
    positivity
  have hale (j : ℕ) : a j≤(m j:ℝ)^(-(D+j)) := by
    have hm' : (1:ℝ)≤m j := by exact_mod_cast (show 1≤m j from le_trans (by omega) (hm j))
    exact Real.rpow_le_rpow_of_exponent_le hm' (by linarith)
  obtain ⟨n,hn⟩ := (dense_grid_series_small_tail R m hm a (fun j=>(ha j).le) hD hale hV hz).exists
  let m' (j : ℕ) := m (j+n)
  let a' (j : ℕ) := a (j+n)
  let s' (j : ℕ) := s (j+n)
  have hm' (j : ℕ) : 2≤m' j := hm (j+n)
  have ha' (j : ℕ) : 0<a' j := ha (j+n)
  have hale' (j : ℕ) : a' j≤(m' j:ℝ)^(-(D+j+1)) := by
    have Hm : (1:ℝ)≤m' j := by exact_mod_cast (show 1≤m' j from le_trans (by omega) (hm' j))
    unfold a' a m'
    apply Real.rpow_le_rpow_of_exponent_le Hm
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have haSer (j : ℕ) : a' j≤(m' j:ℝ)^(-(D+j)) := (hale' j).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤m' j from le_trans (by omega) (hm' j)))
      (by linarith))
  let P := denseGridSeries R m' hm' a'
  have hP (p : DenseGridParams R m') : P p∈V := by
    let E (j : ℕ) := ParameterSpace (Fintype.card {x // x∈tbCentres R (m j)})
    let Q (j : ℕ) (v : E j) := denseClippedGridBlock R (m j) (by have := hm j; omega) (a j) v
    have hn' : ∀ q : ∀ j, E j, (∑' j,Q (j+n) (q (j+n))) ∈ V := hn
    change (∑' j,Q (j+n) (p j)) ∈ V
    exact dense_tail_membership_shift Q n V hn' p

  refine ⟨⟨V,hV,hz,hsub,hstay,s',hs.comp (strictMono_nat_of_lt_succ (by intro j; omega)),
    m',hm',a',ha',hale',P,rfl,
    dense_grid_series_continuous R m' hm' a' (fun j=>(ha' j).le) hD haSer,
    hP,(fun j=>⟨(H (j+n)).1,hk _,(H (j+n)).2.2.1⟩),?_⟩⟩
  intro j
  obtain ⟨_,_,hR,hmo,haw,hpr,hlog⟩ := H (j+n)
  refine ⟨hmo,haw,hpr,?_⟩
  have hjn : (j:ℝ)+1 ≤ ((j+n:ℕ):ℝ)+1 := by
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hR0 : 0≤r (s (j+n)) := zero_le_one.trans hR
  have hmul := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0≤(j:ℝ)+1) hjn 2) hR0
  exact hmul.trans hlog

end RieszChaos.ProofsB
