import Target

open Finset
namespace ShortGap

def ends (n : ℕ) (T : Finset ℕ) := insert 0 (insert n T)

/- Recreate a tuple by inserting a gap of length d just after a. -/
def expand (n d a : ℕ) (Y : Finset ℕ) :=
  ((insert (a+d) (Y.image fun x => if x ≤ a then x else x+d)).erase 0).erase n

def family (n r d : ℕ) : Finset (Finset ℕ) :=
  if d < n then ((Icc 1 (n-d-1)).powersetCard (r-1)).biUnion fun S =>
    (ends (n-d) S).image fun a => expand n d a (ends (n-d) S)
  else ∅

variable {T : Finset ℕ} {n r h : ℕ}

/- A short interval contains a short consecutive gap. Compress that gap,
   retaining its left endpoint as the mark for the inverse map. -/
lemma encode (hr : 1 ≤ r) (ht : T ∈ levBadTuples n r h) :
    ∃ d ∈ Icc 1 (h-1), T ∈ family n r d := by
  obtain ⟨ht,a,ha,c,hc,ac,small⟩ := mem_filter.mp ht
  obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
  have inside (x) (hx : x ∈ T) : 0 < x ∧ x < n := by
    have := mem_Icc.mp (sub hx)
    omega
  have nz : 0 ∉ T := fun e => (inside 0 e).1.false
  have nn : n ∉ T := fun e => (inside n e).2.false
  let X := ends n T
  have top (x) (hx : x ∈ X) : x ≤ n := by
    simp only [X,ends,mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · omega
    · exact le_rfl
    · exact (inside x hx).2.le
  let U := X.filter (a < ·)
  have cu : c ∈ U := mem_filter.mpr ⟨hc,ac⟩
  let b := U.min' ⟨c,cu⟩
  have bc : b ≤ c := min'_le _ _ cu
  obtain ⟨bx,ab⟩ := mem_filter.mp (show b ∈ U from min'_mem _ _)
  have sep (x) (hx : x ∈ X) : x ≤ a ∨ b ≤ x := by
    by_cases l : x ≤ a
    · exact .inl l
    exact .inr (min'_le _ _ (mem_filter.mpr ⟨hx,by omega⟩))
  have bn := top b bx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < T.card by omega)
  have zz := inside z hz
  have splitz := sep z (by simp [X,ends,hz])
  let d := b-a
  have dn : d < n := by unfold d; omega
  have eq : a+d = b := by unfold d; omega
  let f := fun x : ℕ => if x ≤ a then x else x-d
  let Y := (X.erase b).image f
  have inv (x) (hx : x ∈ X.erase b) : (if f x ≤ a then f x else f x+d) = x := by
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    have := sep x hx
    unfold f
    split_ifs <;> omega
  have inj : Set.InjOn f (X.erase b) := by
    intro i hi j hj e
    exact (inv i hi).symm.trans (by rw [e]; exact inv j hj)
  have cy : Y.card = r+1 := by
    unfold Y
    rw [card_image_of_injOn inj,card_erase_of_mem bx]
    unfold X ends
    rw [card_insert_of_notMem (by simp [nz,show 0 ≠ n by omega]),card_insert_of_notMem nn,card]
    omega
  have ya : a ∈ Y := mem_image.mpr ⟨a,mem_erase.mpr ⟨ab.ne,ha⟩,by simp [f]⟩
  have yz : 0 ∈ Y := mem_image.mpr ⟨0,mem_erase.mpr ⟨by omega,by simp [X,ends]⟩,by simp [f]⟩
  have yn : n-d ∈ Y := by
    by_cases e : n = b
    · rwa [e,show b-d = a by omega]
    exact mem_image.mpr ⟨n,mem_erase.mpr ⟨e,by simp [X,ends]⟩,by simp [f,show ¬n ≤ a by omega]⟩
  let S := (Y.erase 0).erase (n-d)
  have sy : ends (n-d) S = Y := by
    unfold ends S
    rw [insert_erase (mem_erase.mpr ⟨by omega,yn⟩),insert_erase yz]
  have ss : S ⊆ Icc 1 (n-d-1) := by
    intro v hv
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    obtain ⟨nv,hv⟩ := mem_erase.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have := top x (mem_erase.mp hx).2
    apply mem_Icc.mpr
    unfold f at *
    split_ifs at * <;> omega
  have cs : S.card = r-1 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨by omega,yn⟩),card_erase_of_mem yz,cy]
    omega
  refine ⟨d,mem_Icc.mpr (by unfold d; omega),?_⟩
  simp only [family,dn,↓reduceIte]
  refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨ss,cs⟩,?_⟩
  rw [sy]
  refine mem_image.mpr ⟨a,ya,?_⟩
  have restore : Y.image (fun x => if x ≤ a then x else x+d) = X.erase b := by
    unfold Y
    rw [image_image]
    exact (image_congr (g := id) inv).trans image_id
  rw [expand,restore,eq,insert_erase bx]
  unfold X ends
  rw [erase_insert (by simp [nz,show 0 ≠ n by omega]),erase_insert nn]

lemma size (hr : 1 ≤ r) (d : ℕ) : (family n r d).card ≤
    (r+1) * (if d < n then (n-d-1).choose (r-1) else 0) := by
  unfold family
  split
  · apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _S ∈ (Icc 1 (n-d-1)).powersetCard (r-1), (r+1) := by
        apply sum_le_sum
        intro S hS
        obtain ⟨_,cs⟩ := mem_powersetCard.mp hS
        apply le_trans card_image_le
        unfold ends
        have := card_insert_le 0 (insert (n-d) S)
        have := card_insert_le (n-d) S
        omega
      _ = _ := by simp [card_powersetCard,Nat.card_Icc,mul_comm]
  · simp

lemma first (n r h : ℕ) (hr : 1 ≤ r) :
    ((levBadTuples n r h).card : ℝ) ≤
      ((r : ℝ) + 1) * ∑ d ∈ Icc 1 (h - 1),
        (if d < n then (Nat.choose (n - d - 1) (r - 1) : ℝ) else 0) := by
  have sub : levBadTuples n r h ⊆ (Icc 1 (h-1)).biUnion (family n r) :=
    fun _ ht => mem_biUnion.mpr (encode hr ht)
  have l := (card_le_card sub).trans card_biUnion_le
  have u := l.trans (sum_le_sum (fun d _ => size (n := n) hr d))
  rw [← mul_sum] at u
  exact_mod_cast u

lemma second (n r h : ℕ) (hr : 1 ≤ r) :
    ((r : ℝ) + 1) * ∑ d ∈ Icc 1 (h - 1),
        (if d < n then (Nat.choose (n - d - 1) (r - 1) : ℝ) else 0) ≤
      ((r : ℝ) + 1) * r * h * (n : ℝ) ^ (r - 1) / (Nat.factorial r : ℝ) := by
  obtain _|r := r
  · omega
  simp only [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  let L := (n : ℝ)^r / r.factorial
  have lp : 0 ≤ L := by unfold L; positivity
  have u (d : ℕ) : (if d < n then ((n-d-1).choose r : ℝ) else 0) ≤ L := by
    split
    · refine (Nat.choose_le_pow_div r _).trans ?_
      unfold L
      gcongr
      omega
    · exact lp
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => u d) (by positivity))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hc : ((h-1 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 1
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc lp) (by positivity))
  unfold L
  apply le_of_eq
  field_simp
end ShortGap
