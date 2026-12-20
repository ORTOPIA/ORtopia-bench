# Acceleration planning for a connected vehicle platoon

## The control problem

On a flat, straight road, each follower plans its acceleration using the position and velocity trajectories announced by its in-neighbors. Its desired gap depends on its own speed and time headway. The communication graph is directed and acyclic, with a spanning tree rooted at the virtual leader. The paper neglects delays, packet losses and communication failures. It describes spacing regulation, leader tracking and string stability as control objectives.

At each update, one follower chooses a full sequence of nominal accelerations. Its current nominal state, recorded spacing errors and received trajectories are fixed during this choice. The follower pays for three quantities at each input stage: departure from the coupled sliding surface, acceleration effort and deviation from its own announced state trajectory. Each charge is an unsquared weighted norm. The predicted nominal state follows Euler dynamics and must satisfy the tube-tightened state domain through the terminal point. The input must satisfy the tightened input domain at every input stage. At the endpoint the follower's sliding value must match the scaled assumed sliding value of its nearest in-neighbor. A nonzero terminal spacing error can satisfy this condition.

The printed input tightening subtracts both the feedback image of the deviation tube and a coefficient times the disturbance interval, in the sense of Pontryagin difference. The paper leaves the second coefficient undefined. Its actual control law adds state-deviation feedback to the first planned input. For a general disturbance interval containing nonzero values, reconstructing the tightening requires the missing coefficient or its exact set image.

## Applied control and announced trajectory updates

At every sample the follower computes its actual acceleration and holds that value until the next sample. The actual position therefore includes the half-acceleration-times-squared-period displacement. Nominal prediction and nominal state advancement both retain the paper's Euler position update.

After each solve, the controller shifts the solution and constructs a virtual acceleration from the old assumed terminal states. The controller uses displayed equations (16)–(17) to advance the old assumed endpoint. Algorithm 1 prints a different terminal branch using the next update's penultimate assumed state and last optimal input. The two branches copy the same solution into announced indices 0 through H−1, which are the indices used by the next local objective. Their announcements can differ at index H. That endpoint can affect subsequent virtual accelerations and terminal messages.
