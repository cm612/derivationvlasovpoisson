module

public import RieszChaos.ProofsB.SignCore.SgeStepChain
public import RieszChaos.ProofsB.SignCore.SgeStepWeight

/-! # Graph estimate for one analytic path update -/
@[expose] public section

open Finset Function

namespace RieszChaos.ProofsB

variable {V κ E X : Type*} [Fintype V] [DecidableEq V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Labels present in a tuple of derivative directions. Multiplicity is
retained in the direction tuple and discarded only for graph incidence. -/
def sgeDirLabels {n : ℕ} (e : Fin n → V × κ) : Finset V :=
  univ.image (fun i => (e i).1)

theorem sge_partition_labels {n : ℕ} (c : OrderedFinpartition n) (e : Fin n → V × κ) :
    (univ : Finset (Fin c.length)).biUnion (fun j => sgeDirLabels (e ∘ c.emb j)) =
      sgeDirLabels e := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, sgeDirLabels, Finset.mem_image,
    Function.comp_apply]
  constructor
  · rintro ⟨j, i, hi⟩
    exact ⟨c.emb j i, hi⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨j, i, rfl⟩ := c.cover k
    exact ⟨j, i, rfl⟩

/-- Directional estimate for an individual link, before time integration
and before summing in the neighbour label. -/
theorem sge_update_link {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : Sym2 V → ℝ} {m n : ℕ} {B L H : ℝ}
    (hω : ∀ r A, 0 ≤ sgwAn ω r A)
    (hn : 0 < n) (hB : 1 ≤ B) (hH : 0 ≤ H) (p q : V)
    {x : E} {f g : E → X} {Q : X × X → Y}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hQ : ContDiffAt ℝ n Q (f x, g x)) (dir : V × κ → E)
    (hleft : ∀ j, 0 < j → j ≤ n → ∀ e : Fin j → V × κ,
      ‖iteratedFDeriv ℝ j f x (dir ∘ e)‖ ≤ (L*B) * sgwAn ω m (insert p (sgeDirLabels e)))
    (hright : ∀ j, 0 < j → j ≤ n → ∀ e : Fin j → V × κ,
      ‖iteratedFDeriv ℝ j g x (dir ∘ e)‖ ≤ (L*B) * sgwAn ω m (insert q (sgeDirLabels e)))
    (houter : ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j Q (f x, g x)‖ * L ^ j ≤ H)
    (e : Fin n → V × κ) :
    ‖iteratedFDeriv ℝ n (fun y => Q (f y, g y)) x (dir ∘ e)‖ ≤
      ∑ c : OrderedFinpartition n, (H * B^n) *
        ∏ j : Fin c.length, (sgwAn ω m (insert p (sgeDirLabels (e ∘ c.emb j))) +
          sgwAn ω m (insert q (sgeDirLabels (e ∘ c.emb j)))) := by
  let A (c : OrderedFinpartition n) (j : Fin c.length) := sgeDirLabels (e ∘ c.emb j)
  let wp (c : OrderedFinpartition n) (j : Fin c.length) := sgwAn ω m (insert p (A c j))
  let wq (c : OrderedFinpartition n) (j : Fin c.length) := sgwAn ω m (insert q (A c j))
  have hB0 := zero_le_one.trans hB
  refine (sge_step_chain hf hg hQ (dir ∘ e)).trans
    (Finset.sum_le_sum fun c _ => ?_)
  obtain ⟨j, _⟩ := c.cover ⟨0, hn⟩
  have hcpos : 0 < c.length := Nat.zero_lt_of_lt j.isLt
  have hi (j : Fin c.length) :
      ‖iteratedFDeriv ℝ (c.partSize j) f x ((dir ∘ e) ∘ c.emb j)‖ +
          ‖iteratedFDeriv ℝ (c.partSize j) g x ((dir ∘ e) ∘ c.emb j)‖ ≤
        (L*B) * (wp c j + wq c j) := by
    rw [mul_add]
    exact add_le_add (hleft _ (c.partSize_pos _) (c.partSize_le _) _)
      (hright _ (c.partSize_pos _) (c.partSize_le _) _)
  have hprod :
      (∏ j : Fin c.length,
        (‖iteratedFDeriv ℝ (c.partSize j) f x ((dir ∘ e) ∘ c.emb j)‖ +
          ‖iteratedFDeriv ℝ (c.partSize j) g x ((dir ∘ e) ∘ c.emb j)‖)) ≤
        ∏ j : Fin c.length, (L*B) * (wp c j + wq c j) :=
    Finset.prod_le_prod₀ (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun j _ => hi j)
  refine (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  let b := ∏ j : Fin c.length, (wp c j + wq c j)
  have hb : 0 ≤ b := Finset.prod_nonneg (fun j _ => add_nonneg (hω _ _) (hω _ _))
  change ‖iteratedFDeriv ℝ c.length Q (f x, g x)‖ *
    (L ^ c.length * B ^ c.length * b) ≤ (H * B ^ n) * (b)
  calc
    _ = (‖iteratedFDeriv ℝ c.length Q (f x, g x)‖ * L ^ c.length) *
        (B ^ c.length * b) := by ring
    _ ≤ H * (B ^ n * b) := by
      refine mul_le_mul (houter _ hcpos c.length_le) ?_ (by positivity)
        hH
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB c.length_le) hb
    _ = _ := by ring

set_option maxHeartbeats 700000 in
/-- A bound on the neighbour terms in an update. The outer link pays
once per summand. Its derivative order accounts for the input scale,
so distinct pre-normalisations of the two path families are allowed. -/
theorem sge_update_neighbours
    {ω : Sym2 V → ℝ} {M m n : ℕ} {C D B L H : ℝ}
    (h : SgeStepWeights ω M C D) (hD : 0 ≤ D) (hM : n*m + (n*m+1) ≤ M)
    (hn : 0 < n) (hB : 1 ≤ B) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (p : V) {x : E} {f : E → X} {g : V → E → X} {Q : V → X × X → X}
    (hf : ContDiffAt ℝ n f x) (hg : ∀ q ∈ univ.erase p, ContDiffAt ℝ n (g q) x)
    (hQ : ∀ q ∈ univ.erase p, ContDiffAt ℝ n (Q q) (f x, g q x))
    (dir : V × κ → E)
    (hleft : ∀ j, 0 < j → j ≤ n → ∀ e : Fin j → V × κ,
      ‖iteratedFDeriv ℝ j f x (dir ∘ e)‖ ≤ (L*B) * sgwAn ω m (insert p (sgeDirLabels e)))
    (hright : ∀ q ∈ univ.erase p, ∀ j, 0 < j → j ≤ n → ∀ e : Fin j → V × κ,
      ‖iteratedFDeriv ℝ j (g q) x (dir ∘ e)‖ ≤ (L*B) * sgwAn ω m (insert q (sgeDirLabels e)))
    (houter : ∀ q ∈ univ.erase p, ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j (Q q) (f x, g q x)‖ * L ^ j ≤ H * ω s(p,q))
    (e : Fin n → V × κ) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ q ∈ univ.erase p, Q q (f y, g q y)) x (dir ∘ e)‖ ≤
      ((Fintype.card (OrderedFinpartition n) : ℝ) * (H * B^n) * ((2*C)^n * D * C)) *
        sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e)) := by
  let A (c : OrderedFinpartition n) (j : Fin c.length) := sgeDirLabels (e ∘ c.emb j)
  let wp (c : OrderedFinpartition n) (j : Fin c.length) := sgwAn ω m (insert p (A c j))
  let wq (q : V) (c : OrderedFinpartition n) (j : Fin c.length) :=
    sgwAn ω m (insert q (A c j))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hC0 : 0 ≤ C := zero_le_one.trans h.one_le
  have hterm (q : V) (hq : q ∈ univ.erase p) :
      ‖iteratedFDeriv ℝ n (fun y => Q q (f y, g q y)) x (dir ∘ e)‖ ≤
        ∑ c : OrderedFinpartition n,
          (H*B^n) * (ω s(p,q) * ∏ j : Fin c.length, (wp c j + wq q c j)) := by
    refine (sge_update_link h.wnonneg hn hB (mul_nonneg hH (h.edge _)) p q hf
      (hg q hq) (hQ q hq) dir hleft (hright q hq) (houter q hq) e).trans ?_
    apply Finset.sum_le_sum
    intro c _
    change (H * ω s(p,q) * B^n) * (∏ j : Fin c.length, (wp c j + wq q c j)) ≤ _
    ring_nf
    exact le_rfl
  have hsum (c : OrderedFinpartition n) :
      (∑ q ∈ univ.erase p, ω s(p,q) * ∏ j : Fin c.length, (wp c j + wq q c j)) ≤
        ((2*C)^n * D * C) * sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e)) := by
    have h0 := sge_product_sum h hD hM p (A c) (univ : Finset (Fin c.length))
      (by simpa using c.length_le)
    rw [sge_partition_labels c e] at h0
    exact h0
  have hd (q : V) (hq : q ∈ univ.erase p) :
      ContDiffAt ℝ n (fun y => Q q (f y, g q y)) x :=
    (hQ q hq).comp x (hf.prodMk (hg q hq))
  calc
    _ ≤ _ := (sge_step_sum hd _).trans (Finset.sum_le_sum fun q hq => hterm q hq)
    _ = ∑ c : OrderedFinpartition n, (H*B^n) *
        (∑ q ∈ univ.erase p, ω s(p,q) * ∏ j : Fin c.length, (wp c j + wq q c j)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ _c : OrderedFinpartition n, (H*B^n) * (((2*C)^n * D * C) *
        sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e))) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hsum c) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring

#print axioms sge_partition_labels
#print axioms sge_update_link
#print axioms sge_update_neighbours

end RieszChaos.ProofsB
