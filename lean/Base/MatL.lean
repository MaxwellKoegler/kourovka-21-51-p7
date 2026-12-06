import Base.X12
import KChk.Orbit
/-!
# Semantics of the flat-matrix operations of `KChk.Orbit`
-/
open KChk Module

namespace K7

lemma mget_flat {c s : ℕ} (f : ℕ → ℕ → ℕ) {a b : ℕ} (ha : a < c) (hb : b < s) :
    mget s ((List.range c).flatMap fun a => (List.range s).map (f a)) a b = f a b := by
  unfold mget vget
  rw [getD_flatMap_range _ s (by simp) 0 c a b ha hb]
  simp [hb]

lemma evH_matOfFn {c s : ℕ} (f : List ℕ → List ℕ) (L : (Fin s → F) →ₗ[F] (Fin c → F))
    (hf : ∀ v, ev c (f v) = L (ev s v)) : evH c s (matOfFn c s f) = L := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [evH_apply, LinearMap.pi_apply_eq_sum_univ L v, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold matOfFn
  rw [mget_flat (fun a b => vget (f (unit s b)) a % 7) a.2 b.2, cast_mod7]
  have h1 := congrFun (hf (unit s b)) a
  rw [ev_unit s b b.2] at h1
  simp only [ev] at h1
  rw [h1, Pi.smul_apply, smul_eq_mul, mul_comm]
  have : (fun j : Fin s => if b = j then (1:F) else 0) = Pi.single b 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [this]

lemma evH_matMul (c d s : ℕ) (A B : List ℕ) :
    evH c s (matMul c d s A B) = evH c d A ∘ₗ evH d s B := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [LinearMap.comp_apply, evH_apply, evH_apply]
  have hm : ∀ b : Fin s, (mget s (matMul c d s A B) a b : F) =
      ∑ j : Fin d, (mget d A a j : F) * mget s B j b := by
    intro b
    unfold matMul
    rw [mget_flat (fun a b => sumRange d (fun j => mget d A a j * mget s B j b) % 7) a.2 b.2,
      cast_mod7, sumRange, cast_sum_range]
    simp only [Nat.cast_mul]
  simp only [hm, Finset.sum_mul, evH_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

lemma ev_mvL (c s : ℕ) (M v : List ℕ) : ev c (mvL c s M v) = evH c s M (ev s v) := by
  funext a
  rw [evH_apply]
  simp only [ev, mvL, vget_map_range _ _ a.2, cast_mod7, sumRange, cast_sum_range, Nat.cast_mul]

lemma evH_powL (d : ℕ) (M : List ℕ) : ∀ n, evH d d (powL d M n) = evH d d M ^ n
  | 0 => by
    rw [powL, pow_zero]
    exact evH_matOfFn id LinearMap.id (fun v => rfl)
  | n + 1 => by rw [powL, evH_matMul, evH_powL d M n, pow_succ']; rfl

end K7
