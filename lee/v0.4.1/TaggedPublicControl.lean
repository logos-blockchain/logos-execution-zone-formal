import TaggedPublic

/-! # Successful public control flow with the unread suffix of the boundary

A suspended private caller may issue another public call or return to the
public job that invoked it. Every active public subtree ends by returning to
such a caller. This stack grammar is the interface between the indexed flat
executor and the earlier burst scanner. -/
set_option autoImplicit false
namespace LEE.V041.Tagged.PublicControl
open WorkStack

mutual
inductive Wait where
  | root
  | callback (rest : Active)
inductive Active where
  | job (j : Job) (rest : Active)
  | close (caller : Wait)
end

inductive Phase where
  | wait (w : Wait)
  | active (a : Active)

inductive Run (h : Handler) : Phase → Side → List Token → Side → Prop where
  | done {s} : Run h (.wait .root) s [] s
  | incoming {k s d w v} : d.sender.isSome = true →
      Run h (.active (.job (.pub d) (.close k))) s w v →
      Run h (.wait k) s (.toPublic d :: w) v
  | resume {a s w v} : Run h (.active a) s w v →
      Run h (.wait (.callback a)) s (.endPrivate :: w) v
  | fire {d a s u sent w v} : dispatch h .visible d s = some (u,sent) →
      Run h (.active (sent.foldr Active.job a)) u w v →
      Run h (.active (.job (.pub d) a)) s w v
  | callback {d a s w v} : d.sender.isSome = true →
      Run h (.wait (.callback a)) s w v →
      Run h (.active (.job (.priv d) a)) s (.toPrivate d :: w) v
  | close {k s w v} : Run h (.wait k) s w v →
      Run h (.active (.close k)) s (.endPublic :: w) v

end LEE.V041.Tagged.PublicControl
