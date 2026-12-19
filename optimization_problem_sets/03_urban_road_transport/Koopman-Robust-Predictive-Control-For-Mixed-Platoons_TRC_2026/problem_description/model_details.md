# Choosing the next acceleration for a mixed vehicle platoon

A cloud controller can send a longitudinal acceleration command to one vehicle. That vehicle is connected and automated, follows a head vehicle, and leads a line of human-driven vehicles. The controller receives two measurements for each platoon vehicle, in order from front to rear. The first is the signed spacing, calculated as the immediate predecessor’s longitudinal position minus the vehicle’s own position. The second is the vehicle’s speed. The head vehicle is outside the platoon. Its measured speed supplies the external disturbance.

## What the controller must decide

At the current measurement time, the controller plans a signed acceleration for every step of a finite horizon and selects a complete predicted physical state at the end of every step. It minimizes the sum, over all steps, of weighted squared spacing errors, speed errors and accelerations. Each vehicle has its own spacing and speed targets, held fixed for this horizon. Spacing and speed have separate weights. Moving one vehicle toward the rear multiplies both tracking weights by the same factor, greater than zero and at most one. All vehicles share one allowable spacing deviation and one allowable speed deviation.

## How uncertainty changes the decision

Offline, persistently exciting histories of specified accelerations, head speeds and additive control-channel perturbations are paired with measured platoon states. Physical noise is bounded and unobserved. An encoder retains the measured coordinates and appends features that help represent nonlinear behavior. Successive samples and bounded error histories determine two sets of matrices. One advances the lifted state. The other projects it back to spacings and speeds. Those sets, the encoder and the error bounds are fixed before planning begins.

The measured state supplies both the starting physical state and its one-point reachable set. The paper leaves the lifted starting set implicit. On the supplied inputs, applying the fixed encoder to the measurement gives its unique lifted starting point. At each step the controller holds the proposed signed command at **one value**. It propagates every combination of previous lifted point, head speed, control-channel perturbation, prediction matrix and lifted error. The head-speed interval is centered on the current reading and the perturbation interval on zero. Their respective magnitude bounds supply the radii. The controller then projects every possible new lifted point with every allowed projection matrix and projection error. The new lifted set carries the uncertainty into the next step.

For each physical coordinate, subtracting its interval halfwidth from its signed center gives the lower endpoint. Adding the halfwidth gives the upper endpoint. At every step the whole box must fit within the target deviations, the state chosen for tracking must lie between both endpoints in every coordinate, and the acceleration must respect both signed limits. Thus a command can make a target attainable in the optimization by moving or widening an interval, but widening the interval also uses up the allowable deviation.

## A one-step decision

The three small inputs have one automated vehicle, 16 human-driven followers and a three-step horizon. The four medium inputs and three large inputs have one automated vehicle and two human-driven followers, with two and three prediction steps respectively. Their supplied encoder adds the absolute value of the first spacing. Their data give exact propagated boxes after the prediction and projection errors are added. The first-spacing center moves by two thirds of the **signed** command. The command’s magnitude affects the current and later widths.

For each input, return the horizon controls and states, the first control, its stage costs and a global lower bound. The online controller applies the first control and then measures the state again. The supplied record covers one horizon optimization.
