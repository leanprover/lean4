/-!
Instance search through a diamond on an output parameter, from the Zulip thread "Instance diamonds
depending on `outParam`s". The subgoal `Middle α ?β` of `Middle.toBottom` carries the instance
argument `Right.toRoot _`, and `Top.toMiddle` provides `Left.toRoot _`. The two agree only once
`?β` is known.
-/

namespace InstArgs

class Root (α : Type) : Type where
  blah : α
class Left (α : Type) extends Root α
class Right (α : Type) extends Root α
class Leaf (α : Type) extends Left α, Right α

class Bottom (_ : Type) (β : outParam Type) [Root β]
class Middle (α : Type) (β : outParam Type) [Root β]
class Top (α : Type) (β : outParam Type) [Root β]

instance Top.toMiddle [Left β] [Top α β] : Middle α β where
instance Middle.toBottom [Right β] [Middle α β] : Bottom α β where

instance Top.toBottom [Leaf β] [Top α β] : Bottom α β := inferInstance

end InstArgs

namespace ImplicitArgs

class Root (α : Type) : Type where
  blah : α
class Left (α : Type) extends Root α
class Right (α : Type) extends Root α
class Leaf (α : Type) extends Left α, Right α

class Bottom (_ : Type) (β : outParam Type) [Root β]
class Middle (α : Type) (β : outParam Type) [Root β]
class Top (α : Type) (β : outParam Type) [Root β]

instance Top.toMiddle {_ : Left β} [Top α β] : Middle α β where
instance Middle.toBottom {_ : Right β} [Middle α β] : Bottom α β where

instance Top.toBottom [Leaf β] [Top α β] : Bottom α β := inferInstance

end ImplicitArgs
